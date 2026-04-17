import time
import datetime
import os
import subprocess
import string
import xml.etree.ElementTree
import glob
import re
import json
import html
import git 
from git import Repo
import multiprocessing
import sys 
import argparse
from collections import Counter
import sqlite3
import shutil



#functions for the file-level coupling
def getCommits(g):
	return g.log('--pretty=%H','--reverse').split('\n')

def processDiffs(diffs):
    for f1 in diffs: # look through modified files in the child commit
        for f2 in diffs: # for each file check every other file
            if (f1 < f2): #do lexicographical comparison to create simple ordering
                incMap(f1, f2) 

def processCommit_1(c1):
	#g.checkout(commitID)
    c2 = c1.parents[0] #parent commit object
    diff = c1.diff(c2) #list of Diff objects that goes from child to parent
    commitSizes.append(len(diff))
    if len(diff) > maxCommitFiles:
        ignoredCommits.append(c1.hexsha + ' ignored. [TooLarge:'+str(len(diff))+']')
        return commitIndex + 1
    diffs = [ d.a_path for d in diff ] #diffs become list of file paths that were in the child
    processDiffs(diffs)
    return commitIndex + 1

def processCommit_2(c1):
	#g.checkout(commitID)
    c2 = c1.parents[0]
    diff_1 = c1.diff(c2)
    c3 = c1.parents[1]
    diff_2 = c1.diff(c3)

    diffs_1 = [ d.a_path for d in diff_1 ] #Files that changed from c2 to c1
    diffs_2 = [ d.a_path for d in diff_2 ] #Files that changed from c3 to c1
    diffs = set(diffs_1).intersection(set(diffs_2))
    commitSizes.append(len(diffs))
    if len(diffs) > maxCommitFiles:
        ignoredCommits.append(c1.hexsha + ' ignored. [TooLarge:'+str(len(diffs))+']')
        return commitIndex + 1   
    processDiffs(diffs)
    return commitIndex + 1


def processCommit(repo, commitID, commitIndex):
	#g.checkout(commitID)
    c1 = repo.commit(commitID)
    if (percent > 0 and commitIndex % (percent*10) == 0):  
       printLog(str(int((commitIndex / len(commitIDs))*100))+'% (commit ' + str(commitIndex) +  ' / ' + str(len(commitIDs)) + ')') 
    if len(c1.parents) == 1: #Ignore merge commits and commits without parents
        return processCommit_1(c1)
    if len(c1.parents) == 2: 
        return processCommit_2(c1) 
    return commitIndex + 1 # Commit has no parent

ids = {}
idc = 0

def getId(s):
    global idc
    global ids
    if(s not in ids):
        ids[s] = idc
        idc += 1
    return ids[s]

def incMapID(a, b): 
    if a not in map:
        map[getId(a)] = {}
    if b not in map[getId(a)]:
        map[getId(a)][getId(b)] = 0 
    map[getId(a)][getId(b)] = map[getId(a)][getId(b)] + 1



def incMap(a, b): #map of files
    if a not in map:
        map[a] = {}
    if b not in map[a]:
        map[a][b] = 0
    map[a][b] = map[a][b] + 1 # used to check which files are linked together often

def cutPercentile(list, percentile):
    list.sort()
    if not list:
        return 0
    printLog('99%: ' + str(list[int(0.99*(len(list)-1))]))
    printLog('99.9%: ' + str(list[int(0.999*(len(list)-1))]))
    printLog('99.99%: ' + str(list[int(0.9999*(len(list)-1))]))
    indexPercentile = int(percentile*(len(list)-1))
    printLog('Percentile index: '+str(indexPercentile))
    printLog(str(percentile*100)+'%: '+str(list[indexPercentile]))
    printLog('avg: '+str(sum(list[:indexPercentile]) / indexPercentile))
    printLog('median: '+str(list[int(indexPercentile/2)]))
    return list[:indexPercentile]


def module_boundary_evaluation(stronglyCoupled): #stronglyCoupled is a list of tuples with first element being number of times coupling occurs. then the next two elements are file paths that are coupled
    #write to the strong_ec.txt giving a score of the connections based on the 1/n formula
    global file_stronglyCoupled_text
    for i,couple in enumerate(stronglyCoupled):
        file1=(couple[0].split('/'))[:-1]
        file2=(couple[1].split('/'))[:-1]
        smaller,larger = (file1,file2) if (len(file1)<=len(file2)) else (file2,file1)
        score=0
        for index in range(len(smaller)):
            if smaller[index]!=larger[index]:
                score+=2*(1/(index+2))
        for remainder in range(len(larger)-len(smaller)):
            score+=1/(len(smaller)+2+remainder)
        file_stronglyCoupled_text[i]+=(" with module boundary score of " + str(score))
        pair_scores[(couple[0],couple[1])]=score #store in global variable for later


def create_file_data(conn):
    with conn:
        conn.execute("""
        CREATE TABLE IF NOT EXISTS counts (
            file1 TEXT,
            file2 TEXT,
            count INTEGER,
            PRIMARY KEY (file1, file2)
        )
        """)
        conn.execute("""
            CREATE INDEX IF NOT EXISTS idx_count ON counts(count)
        """)



#end of functions meant for file-level coupling


#functions for method-level coupling

def content(tag):
    #return (dom.text or '') + ''.join(map(xml.etree.tostring, dom)) + (dom.tail or '')
    #return (tag.text or '') + ''.join(xml.etree.ElementTree.tostring(e) for e in tag) + (tag.tail or '')
    return ''.join(xml.etree.ElementTree.tostring(e) for e in tag)

# Returns a string representation of a type (without final, annotations, etc) in a srcmML string of a parameter 
def getTypeName(s1):
    result = []
    s1 = re.sub(r'<ns0:specifier>.*?</ns0:specifier>', '', s1)
    for s2 in re.findall(">.*?<",s1):
        r = html.unescape(s2).replace("<ns0:name>","").replace("</ns0:name>","").replace(" ","").replace("\n","").replace("\t","").replace(",","&")
        r_pure = r[1:len(r)-1]
        if (r_pure != ""):
            result.append(r_pure)     
    return "".join(result)

# Returns a string representation of the types (without final, annotations, etc) in included in a srcmML string of a parameter list 
def getTypes(s):
    p = "<ns0:type>.*?</ns0:type>"
    result = []
    for s1 in re.findall(p,s):
        result.append(getTypeName(s1))
    return ", ".join(result)



def get_full_text(elem):
    return ''.join(elem.itertext()).strip() if elem is not None else None

def safe_get_text(elem):
    if elem is None:
        return None
    return get_full_text(elem)

def tag_to_sig(XML_func):
    SRC_NS = "http://www.srcML.org/srcML/src"
    NS = f"{{{SRC_NS}}}"

    # Function name
    name_elem = XML_func.find(f'{NS}name')
    func_name = safe_get_text(name_elem)
    if not func_name:
        return None  # skip functions we can't extract a name from

    # Return type (may be missing for constructors/destructors)
    type_elem = XML_func.find(f'{NS}type')
    func_type = safe_get_text(type_elem)

    # Parameters
    params = []
    for p in XML_func.findall(f'{NS}parameter_list/{NS}parameter'):
        decl = p.find(f'{NS}decl')
        if decl is None:
            continue

        param_type = safe_get_text(decl.find(f'{NS}type'))
        param_name = safe_get_text(decl.find(f'{NS}name'))

        if param_type and param_name:
            params.append(f"{param_type} {param_name}")
        elif param_type:
            params.append(param_type)
        elif param_name:
            params.append(param_name)

    # Build signature
    if func_type:
        return f"{func_type} {func_name}({', '.join(params)})"
    else:
        return f"{func_name}({', '.join(params)})"





def extract_source(elem): #get lines of source code from XML recursively
    parts = [] 
    def walk(e):
        if e.text:
            parts.append(e.text)
        for child in e:
            walk(child)
            if child.tail:
                parts.append(child.tail)

    walk(elem)
    return ''.join(parts)


def normalize_cpp(code): #take in lines of source code and replace tabs or unncessary spaces with just one space
    lines = code.splitlines()
    out = []
    for line in lines:
        line = re.sub(r'[ \t]+', ' ', line.strip())
        if line:           # drop empty lines if you want
            out.append(line)
    if out[-1]=='}': #get rid of closing brackets
        out.pop()
    if out[0]=='{': #get rid of opening brackets
        out=out[1:]
    return out


def getMethodMap(fileName): #fileName should already be containing XML

    methodMap = {} #local variable
    try: #goes through the XML file to produce map with keys being function names and bodies being the values
        e = xml.etree.ElementTree.parse(fileName).getroot() #parses XML and returns the root
        #xml.etree.ElementTree.parse(fileName) returns ElementTree object, getroot() returns the root element. Element stores tag name, attributes, text, and reference to child elements
        namespace='{http://www.srcML.org/srcML/src}' #the srcML URL is a namespace
        for i in e.iter(namespace+'function'): #e.iter('{http://www.srcML.org/srcML/src}function') goes through the tree and returns elements which are function tags
            for elem in i.iter():      # walks all elements in the function, including the block and everything inside it
                for child in list(elem):       # only looks at direct children of this element
                    if child.tag == namespace + 'comment': #look for the comments and remove them
                        elem.remove(child)
            #m = xml.etree.ElementTree.tostring(i).decode() #tostring converts to bytes, decode converts it to python string
            #m_head = m[0:m.index('<ns0:block>')].replace('\n', '').replace('\t', '') #stores the head as line of xml
            m_head = tag_to_sig(i) #Takes in the function element object and extracts the function signature string. Example: "int foo(int x)"
            if not m_head:
                continue  # skip functions we couldn't parse
            block_element = i.find(namespace+'block') #find block element object
            raw_code = extract_source(block_element) #get raw source code
            m_body = normalize_cpp(raw_code) #get lines of raw code so that m_body is a list
            methodMap[m_head] = m_body #store in map
    except ET.ParseError as e:
        # silently skip “junk after document element” errors
        if "junk after document element" not in str(e):
            printLog("Caught an Exception")
            log = f"#### Error: {e} on file: {fileName}"
            printLog(log)
    except Exception as e:
        printLog("Caught an Exception")
        log = f"#### Error: {e} on file: {fileName}"
        printLog(log)
    finally:
        return methodMap
    
def storeXML(s_fileName, content):
    directory = os.path.dirname(s_fileName)
    if not os.path.exists(directory):
        os.makedirs(directory)
    with open(s_fileName, 'w') as file:
        file.write(content.encode('ascii', errors='ignore').decode())

def clearMethodMaps():
    global methodMap
    global methodMap_r
    global methodMap_counter
    methodMap = {}
    methodMap_r = {}
    methodMap_counter = 0

# Maps the method index to the method signature (incl. path)
def getMethodName(index):   
    if int(index) in methodMap_r:
        return str(methodMap_r[int(index)])
    if str(index) in methodMap_r:
        return str(methodMap_r[str(index)])
    return None



# Maps the method signture (incl. path) to the method index
def getMethodIndex(name):
    if name not in methodMap: 
        addMethod(name)
    return methodMap[name]

# Add a method signature (incl. path) to the index
def addMethod(name):
    global methodMap_counter
    methodMap[name] = methodMap_counter
    methodMap_r[methodMap_counter] = name
    methodMap_counter += 1

# Add a method signature alias (incl. path) for an existing method
# Used to track method identity
def addMethodName(originalName, newName):
    methodMap[newName] = getMethodIndex(originalName)

# Stores the method index temps on the hard disk
def writeMethodMaps():
    with open(methodMapFileName, 'w') as fd:
        json.dump(methodMap, fd)
    with open(methodMap_rFileName, 'w') as fd:
        json.dump(methodMap_r, fd)

# Reads the method index temps from the hard disk.
def readMethodMaps():
    global methodMap
    global methodMap_r
    global methodMap_counter
    with open(methodMapFileName, 'r') as fd:
        methodMap = json.load(fd, cls=Decoder)
    with open(methodMap_rFileName, 'r') as fd:
        methodMap_r = json.load(fd, cls=Decoder)
    methodMap_counter = len(methodMap_r)

def block_compare(child_block, parent_block): #block2 is the parent. block1 is the child. Check if child shares enough lines with parent. Don't do it based on the smaller block
#    small, large = (block1, block2) if len(block1) <= len(block2) else (block2, block1)
    needed = len(parent_block) // 2
    matches = 0
    counts = Counter(child_block)
    for line in parent_block:
        if counts[line] > 0:
            matches += 1
            counts[line] -= 1
    if len(parent_block)!=0:
        return (matches>=needed,matches/len(parent_block)) #(boolean whether or not it is a match, percentage it matches divided by 100)
    else:
        return (matches>=needed, 0)


def getChangedMethods(diffs, childCommit, parentCommit):
    changedMethods_fileName = srcMLPath + '/' + childCommit.hexsha +'/changed_methods.txt'
    # if (os.path.isfile(changedMethods_fileName)): probably uncomment later
    #     with open(changedMethods_fileName, "r") as text_file:
    #         return text_file.readlines()            
    #we only care about the commits that change the pairs
    changedMethods = []
    diffs_to_check=[]
    for index,diff in enumerate(diffs): # go through the diff objects
        other_files=[]
        diff_tup=()
        if diff.a_path in file_dictionary and ((diff,diff.a_path) not in diffs_to_check and (diff,diff.b_path) not in diffs_to_check): #if you find one of the strong then start looking for its pair
            other_files=file_dictionary[diff.a_path]
            diff_tup=(diff,diff.a_path)
        if diff.b_path in file_dictionary and ((diff,diff.b_path) not in diffs_to_check and (diff,diff.a_path) not in diffs_to_check):
            other_files=file_dictionary[diff.b_path]
            diff_tup=(diff,diff.b_path)
        if other_files!=[]:  #if we found a strong then look for its pair
            diffs_to_check.append(diff_tup)
            for other in diffs[index+1:]:         # go through the rest of the diff objects
                if (other.a_path in other_files) and (other,other.a_path) not in diffs_to_check: #if we find the second file in the pair then add to diffs_to_check
                    diffs_to_check.append((other,other.a_path))
                elif (other.b_path in other_files) and (other,other.b_path) not in diffs_to_check:
                    diffs_to_check.append((other,other.b_path))
    for f1,pathName in diffs_to_check:
        filename, file_extension = os.path.splitext(f1.a_path)
        if file_extension == '.java':
            lang = "Java"
        elif file_extension == '.cpp' or file_extension == '.cc':
            lang = "C++"
        elif file_extension == '.c':
            lang = "C"
        else:
            continue
            
        # if any(testDirectory in filename for testDirectory in testDirectories):
        #     continue
            
        if (f1.b_blob is None) or (f1.a_blob is None):
            continue # file created or removed
    
        srcMLparent_fileName = srcMLPath + '/' + parentCommit.hexsha +'/'+  f1.b_path #possible but here
        srcMLchild_fileName = srcMLPath + '/' + childCommit.hexsha +'/'+  f1.a_path
        
        if (not os.path.isfile(srcMLparent_fileName)):
            # Run srcML on the parent commit file
            parent_src = f1.b_blob.data_stream.read().decode('ascii', errors='ignore')
            p = subprocess.Popen(['srcml', '--language', lang], stdout=subprocess.PIPE, stdin=subprocess.PIPE, stderr=subprocess.STDOUT, creationflags=subprocess_flags) 
            parent_srcml = p.communicate(input=parent_src.encode())[0].decode()
            
            storeXML(srcMLparent_fileName, parent_srcml)
        methodMap1 = getMethodMap(srcMLparent_fileName)

        if (not os.path.isfile(srcMLchild_fileName)):        
            # Run srcML on the childcommit file
            child_src = f1.a_blob.data_stream.read().decode('ascii', errors='ignore')
            p = subprocess.Popen(['srcml', '--language', lang], stdout=subprocess.PIPE, stdin=subprocess.PIPE, stderr=subprocess.STDOUT, creationflags=subprocess_flags) 
            child_srcml = p.communicate(input=child_src.encode())[0].decode()
            
            storeXML(srcMLchild_fileName, child_srcml)
        methodMap2 = getMethodMap(srcMLchild_fileName)

        # Check which methods have changed
        # TODO: consider added / removed methods and changes to the method body
        for k in methodMap1:
            if (k in methodMap2) and (methodMap1[k] != methodMap2[k]):
                changedMethods.append(pathName +'/'+ k)
                if (f1.a_path != f1.b_path):
                    addMethodName(f1.a_path +'/'+ k, f1.b_path +'/'+ k)
            elif k not in methodMap2: #compare the bodies, and if 50% of lines of the smaller body are shared in order and if it isn't already in changedMethods, then add it to changed methods and handle the naming problem
                possible_matches={}
                for k2 in methodMap2:
                    if (pathName +'/'+ k2) not in changedMethods: #only go through the methods in methodMap2 which have not already been linked to another method
                        match,fraction=block_compare(methodMap1[k], methodMap2[k2])
                        if match:
                            possible_matches[fraction]=pathName +'/'+ k2
                if possible_matches:
                    changedMethods.append((possible_matches[max(list(possible_matches.keys()))],pathName +'/'+ k)) #if the changedMethods contains a tuple, it means that the name was changed but it is still same method
        try: 
            if os.path.isfile(srcMLparent_fileName): 
                os.remove(srcMLparent_fileName) 
        except Exception as e: 
            printLog(f"Warning: could not delete srcML files: {e}")

    directory = os.path.dirname(changedMethods_fileName)
    if not os.path.exists(directory):
        os.makedirs(directory)
    with open(changedMethods_fileName, 'w') as file:
        for item in changedMethods:
            if isinstance(item,str):
                file.writelines(item+'\n')
            else: 
                file.writelines(item[0] + " name changed to " + item[1]+'\n')
                
    commit_dir = srcMLPath + '/' + parentCommit.hexsha
    try:
        if os.path.isdir(commit_dir):
            shutil.rmtree(commit_dir)  # deletes directory and all files inside
    except Exception as e:
        printLog(f"Warning: could not delete commit directory {commit_dir}: {e}")

    return changedMethods

# Increment the coupling matrix for one pair of methods in changed in commit object
def m_incMap(methodSignature_a, methodSignature_b, commit):
    global m_map
    temp_map={}
    if isinstance(methodSignature_a, tuple):
        m_map[methodSignature_a[1]]={}
        if methodSignature_a[0] in m_map:
            m_map[methodSignature_a[1]] = m_map.pop(methodSignature_a[0])
        temp_map=m_map[methodSignature_a[1]]
    else:
        if methodSignature_a not in m_map:
            m_map[methodSignature_a] = {}
        temp_map=m_map[methodSignature_a]
    if isinstance(methodSignature_b, tuple):
        temp_map[methodSignature_b[1]]=set()
        if methodSignature_b[0] in temp_map:
            temp_map[methodSignature_b[1]] = temp_map.pop(methodSignature_b[0])
        temp_map[methodSignature_b[1]].add(commit.hexsha)
    else:
        if methodSignature_b not in temp_map:
            temp_map[methodSignature_b] = set()
        temp_map[methodSignature_b].add(commit.hexsha)

def m_processDiffs(diffs, c1, c2): #c1 is child c2 is parnet
    changedMethods = getChangedMethods(diffs, c1, c2)
    changedMethods = set(changedMethods)
    for m1 in changedMethods:
        for m2 in changedMethods:
            tup1=m1
            tup2=m2
            if isinstance(m1,tuple): #if it is a tuple, it has changed names
                m1=m1[0]
            if isinstance(m2,tuple):
                m2=m2[0]
            f1_path=m1[:m1.rfind('/')] #for each pair of changed methods, get their file path, if the methods come from the same file don't pair them
            f2_path=m2[:m2.rfind('/')]
            if f1_path==f2_path:
                continue
            if f1_path not in file_dictionary: 
                continue
            if (m1 < m2 and f2_path in file_dictionary[f1_path]):
                m_incMap(tup1, tup2, c1)

# Process a commit with one parent.
def processSingleParentCommit(commitID, commit):
    global commitSizes
    global ignoredCommits
    global repo
    parentCommit = commit.parents[0]
    diff = commit.diff(parentCommit) #parent b_path. child a_path
    commitSizes.append(len(diff))
    if len(diff) > maxCommitFiles:
        ignoredCommits.append(commitID + ' ignored. [TooLarge:'+str(len(diff))+']')
        return
    diffs = [ d for d in diff ]
    m_processDiffs(diffs, commit, parentCommit)

def processMergeCommit(commitID):
    ignoredCommits.append(commitID + ' ignored. [Merge Commit not supported]')
    return #Merge commits cannot been processed yet, because a diff on srcML files have to be done 

def processOrphanCommit(commitID):
    ignoredCommits.append(commitID + ' ignored. [Orphan Commit]')
    return

def m_processCommit(repo, commitID):
	#g.checkout(commitID)
    c1 = repo.commit(commitID)
    if len(c1.parents) == 0:
        processOrphanCommit(commitID)
    elif len(c1.parents) == 1:
        processSingleParentCommit(commitID, c1)
    elif len(c1.parents) == 2: 
        processMergeCommit(commitID) 

def cutPercentile(list, percentile):
    list.sort()
    if not list:
        return 0
    printLog('99%: ' + str(list[int(0.99*(len(list)-1))]))
    printLog('99.9%: ' + str(list[int(0.999*(len(list)-1))]))
    printLog('99.99%: ' + str(list[int(0.9999*(len(list)-1))]))
    indexPercentile = int(percentile*(len(list)-1))
    if indexPercentile:
        printLog('Percentile index: '+str(indexPercentile))
        printLog(str(percentile*100)+'%: '+str(list[indexPercentile]))
        printLog('avg: '+str(sum(list[:indexPercentile]) / indexPercentile))
        printLog('median: '+str(list[int(indexPercentile/2)]))
    return list[indexPercentile]

# Used the stronglyCoupledPercentile to get the list of method pairs that are above the strong coupling threashold.
def createStronglyCoupled():
    # global stronglyCoupled
    global stronglyCoupledPercentile
    global m_map
    global reportText
    global method_ev_threshold
    if not method_ev_threshold:
        method_ev_threshold = prevMethod_ev
        if not prevMethod_ev:
            method_ev_threshold = cutPercentile(m_list_viz,stronglyCoupledPercentile)
    printLog("ev_threshold: " + str(method_ev_threshold)) 
    stronglyCoupled = []
    stronglyCoupled_text = []
    connection=sqlite3.connect("method_data.db")
    with connection:
        stronglyCoupled=connection.execute("""
        SELECT sig1, sig2, count, commits
        FROM method_counts
        WHERE count > ?
    """, (method_ev_threshold,)).fetchall()
    for key_1,key_2,count,commits_json in stronglyCoupled:
        commits=json.loads(commits_json) if commits_json else []
        file1=key_1[:key_1.rfind('/')]
        file2=key_2[:key_2.rfind('/')]
        score=pair_scores[(file1,file2)]
        if not score:
            continue
        stronglyCoupled_text.append("Commits: " + str(count) + "; Module Boundary Score: " + str(score) + '; ' + key_1 + ' WITH ' + key_2 + ' commits: ' + str(commits))
    with open('./m_strong_ec.txt', 'w') as file:
        file.writelines(["%s\n" % item  for item in stronglyCoupled_text])
    log = (str(len(stronglyCoupled_text))+' strongly coupled meta objects have been detected.')
    reportText += "<p>" + log + "</p>"
    printLog(log)

def create_method_data(conn):
    with conn:
        conn.execute("""
        CREATE TABLE IF NOT EXISTS method_counts (
            sig1 TEXT,
            sig2 TEXT,
            count INTEGER,
            commits TEXT,  -- store JSON array
            PRIMARY KEY (sig1, sig2)
        )
        """)
        conn.execute("""
            CREATE INDEX IF NOT EXISTS idx_count ON method_counts(count)
        """)

#end of functions meant for method-level coupling

#Global Variables
percent=0
commitIDs=0
commitSizes=[]
maxCommitFiles = 50 #Ignore too large commits. 
map = {}
commitIndex = 0
stronglyCoupledPercentile = 0.999
warningThreashold = 6 #Default: 6
file_stronglyCoupled_text=[]
file_dictionary={}
strong_file="./strong_ec.txt" #here we can extract the file path for the files that are evolutionary coupled
file_ev_threshold=0

methodMap = {}
methodMap_r = {}
methodMap_counter = 0
m_map={}
reportText = ""
ignoredCommits=[]
repo=None
srcMLPath="/Users/kaibacker/UCLA_Classes/research/CbM/evolutionary_coupling/primary_script/srcML_files"
subprocess_flags=0
m_list_viz=[]
pair_scores={}
method_ev_threshold=0
#todo figure out option setting in CbM_method_track_module.ipynb later



def file_level_coupling():

    printLog("CPU count: " + str(multiprocessing.cpu_count()))
    global commitIndex
    commitIndex = 0
    global commitIDs
    printLog(str(len(commitIDs)) + ' commits to analyze ...')
    global percent
    percent = int(len(commitIDs)/100) 
    if not percent: 
        percent=1

    ignoredCommits = []

#UNCOMMENT STARTING HERE
    start = time.time()

    for commitID in commitIDs: #go through every commit and process it. commitIndex becomes
        commitIndex = processCommit(repo, commitID, commitIndex)

    end = time.time()
    printLog('Analyzis took '+str(int((end - start)/60))+' minutes.')

    if commitIDs:
        with open('./ignoredCommits.txt', 'w') as file:
            file.writelines(["%s\n" % item  for item in ignoredCommits])
        printLog(str(len(ignoredCommits))+' commits ignored.')

#uncomment ending here
    #len(map)


    list_viz = [] #list_viz contains number of times each connection (connection between two specific files) appears. The higher average connection means more files are connected to each other throughout commits
    worst_pair=("","",0)
    for key_1 in map:
        for key_2 in map[key_1]:
            if(map[key_1][key_2]):
                if map[key_1][key_2]>worst_pair[2]:
                    worst_pair=(key_1,key_2,map[key_1][key_2])
                list_viz.append(map[key_1][key_2])
    #print('The worst has pair has been changed ' + str(worst_pair[2]) + ' times together.')
    if map:
        printLog('The worst file pair is '+ worst_pair[0] + ' and ' + worst_pair[1])

    list_viz_cut = cutPercentile(list_viz, stronglyCoupledPercentile)
    global file_ev_threshold
    if not file_ev_threshold:
        if not prevFile_ev: 
            file_ev_threshold=cutPercentile(list_viz,stronglyCoupledPercentile)
        else:
            file_ev_threshold=prevFile_ev
    #file_ev_threshold = 10
    stronglyCoupled = []
    global file_stronglyCoupled_text
    file_stronglyCoupled_text = []
    connection=sqlite3.connect("file_data.db") #connect to file SQL table
    create_file_data(connection)
    with connection: 
        for key_1 in map:
            for key_2 in map[key_1]:
                value=map[key_1][key_2]
                connection.execute("""
                INSERT INTO counts (file1, file2, count)
                VALUES (?, ?, ?)
                ON CONFLICT(file1, file2)
                DO UPDATE SET count = count + ?
                """, (key_1, key_2, value, value))
        stronglyCoupled = connection.execute("""
        SELECT file1, file2, count
        FROM counts
        WHERE count > ?
        """, (file_ev_threshold,)).fetchall()
        for file1,file2,count in stronglyCoupled:
            file_stronglyCoupled_text.append(str(count) + ': ' + file1 + ' WITH ' + file2)
    module_boundary_evaluation(stronglyCoupled)
    file_stronglyCoupled_text.sort(reverse=True)
    stronglyCoupled.sort(reverse=True)

    with open('./strong_ec.txt', 'w') as file:
        file.writelines(["%s\n" % item  for item in file_stronglyCoupled_text])
    printLog(str(len(file_stronglyCoupled_text))+' strongly coupled meta objects have been detected.')
    

    global file_dictionary
    for couple in stronglyCoupled:
        if couple[0] not in file_dictionary:
            file_dictionary[couple[0]]=[]
        file_dictionary[couple[0]].append(couple[1])
        if couple[1] not in file_dictionary:
            file_dictionary[couple[1]]=[]
        file_dictionary[couple[1]].append(couple[0])
   
def method_level_coupling():
    global commitIDs
    percent = int(len(commitIDs)/100)
    if not percent:
        percent=1

    global commitIndex
    commitIndex = 0
    map = {}
    reportText = ""

    global ignoredCommits
    ignoredCommits = []
    commitSizes = []

    start = time.time()

    for commitID in commitIDs:
        m_processCommit(repo, commitID)
        commitIndex += 1
        if commitIndex%(10*percent)==0:
            printLog(str((((commitIndex/percent)//10)-1)*10)+"%")

    end = time.time()

    log = 'Analyzis took '+str(int((end - start)/60))+' minutes.'
    reportText += "<p>" + log + "</p>"
   # print(log)
    
    #print(str(commitIndex)+' / '+str(len(commitIDs)))

    #global reportText # from out()
#    global list_viz 
    global m_list_viz
    m_list_viz = []
    printLog("length of m_map is " + str(len(m_map)))
    
    method_connection=sqlite3.connect("method_data.db")
    create_method_data(method_connection)
    with method_connection:
        for key_1 in m_map:
            for key_2 in m_map[key_1]:
                new_commits = list(m_map[key_1][key_2])  # convert set to list
                value = len(new_commits)
                # Fetch existing commits if they exist
                row = method_connection.execute(
                    "SELECT commits FROM method_counts WHERE sig1=? AND sig2=?",
                    (key_1, key_2)
                ).fetchone()
                if row and row[0]:
                    existing_commits = json.loads(row[0])
                    merged_commits = list(set(existing_commits + new_commits))
                    new_count = len(merged_commits)
                else:
                    merged_commits = new_commits
                    new_count = value
                # Insert or update
                method_connection.execute("""
                    INSERT INTO method_counts (sig1, sig2, count, commits)
                    VALUES (?, ?, ?, ?)
                    ON CONFLICT(sig1, sig2)
                    DO UPDATE SET count = excluded.count, commits = excluded.commits
                """, (key_1, key_2, new_count, json.dumps(merged_commits)))
                if(m_map[key_1][key_2]):
                    m_list_viz.append(len(m_map[key_1][key_2]))
    # log = ('The worst pair has been changed ' + str(max(m_list_viz)) + ' times together.')
    # reportText += "<p>" + log + "</p>" 
    #print(log)
    
    
    createStronglyCoupled()


def printLog(message):
    print(message)
    print(message, file=output)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description="Usage: python3 primary_script.py <repository path> <file threshold> <method threshold>")
    parser.add_argument("repo_path", help="Path to Git repository")
    parser.add_argument("file_threshold", nargs="?", default=0, type=int)
    parser.add_argument("method_threshold", nargs="?", default=0, type=int)
    arguments=parser.parse_args()
    gitRepo = arguments.repo_path #Path to the repository relative to the jupyter notebook or absolute
    g = git.Git(gitRepo)  
    repo = Repo(gitRepo)
    file_ev_threshold=arguments.file_threshold
    method_ev_threshold=arguments.method_threshold
    commitIDs = getCommits(g)

    prevNumCommits=0
    prevFile_ev=None
    prevMethod_ev=None

    if os.path.exists("output.txt"):
        with open("output.txt", "r") as f:
            line1 = f.readline().strip()
            line2 = f.readline().strip()
            line3 = f.readline().strip()

        # Extract numbers
        prevNumCommits = int(line1.split()[0])
        prevFile_ev = int(line2.split(":")[1].strip())
        prevMethod_ev = int(line3.split(":")[1].strip())

    commitIDs=commitIDs[prevNumCommits:]
    # if file_ev_threshold==prevFile_ev and method_ev_threshold==prevMethod_ev: #if the ev_threshold is the same
    #     if prevNumCommits==len(commitIDs):  #if the ev_threshold is same and so is number of commits, we've already done this
    #         print("Already Computed")
    #         sys.exit(0)
        # else: 
        #     if prevFile_ev!=0 and prevMethod_ev!=0: #if the ev_threshold is the same but number of commits aren't then we've already done part of the work
        #         commitIDs=commitIDs[prevNumCommits:]

            

    output=open("output.txt","w")
    print(str(prevNumCommits+len(commitIDs))+" commits ",file=output)
    print("File Ev_threshold: " + str(file_ev_threshold),file=output)
    print("Method Ev_threshold: " + str(method_ev_threshold),file=output)
    
 

    cwd=os.getcwd()
    srcMLPath=cwd+"/srcML_files"

    file_level_coupling()
    method_level_coupling()
    output.close()