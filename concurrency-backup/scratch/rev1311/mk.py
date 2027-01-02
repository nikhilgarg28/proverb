import json,copy
load=lambda f: json.load(open(f))
def w(n,j): json.dump(j,open(f'ed-{n}.json','w'))
b=load('j/no-needs--twice.json'); D=copy.deepcopy
def S(j): return j['program']['statics']
w('base',b)
x=D(b); S(x)[0]['shared']=False; w('unshared',x)
x=D(b); x['program']['statics']=[]; w('gone',x)
x=D(b); S(x)[0]['name']='LOG2'; w('renamed',x)
x=D(b); S(x)[0]['mutable']=True; w('mutable',x)
x=D(b); S(x).insert(0,{'name':'A','ty':{'int':{'width':32,'signed':False}},'init':{'const':{'c':{'int':{'signed':False,'value':'1','width':32}}}},'mutable':False}); w('moved',x)
y=D(x); S(y)[0]['name']='LOG'; w('dup',y)
# associated type
u32=b['program']['fns'][0]
B={'named':{'args':[],'indices':[],'name':'Beside'}}
C={'named':{'args':[],'indices':[],'name':'Beside2'}}
def al(t):
    x=D(b);p=x['program']
    d=[d for d in p['structs'] if d['name']=='Beside'][0]; e=D(d); e['name']='Beside2'; p['structs'].append(e)
    p['traits'].append({"assocParams":[],"assocs":["Out"],"defaults":[],"indices":[],"interface":{"lam":{"body":{"const":{"levels":[],"name":"Bool"}},"domain":{"sort":{"u":1}}}},"members":[],"name":"Al","params":[],"supers":[]})
    i=D(p['impls'][0]); i.update(name='al_b',trait='Al',members=[],assocTys=[["Out",t]],ty=B); p['impls'].append(i)
    S(x)[0]['ty']={"assoc":{"args":[B],"evidence":[{"impl":{"name":"al_b","types":[],"indices":[],"reqs":[]}}],"indices":[],"name":"Out","trait":"Al"}}
    return x
w('assoc1',al(B)); w('assoc2',al(C))
# read by name
r=load('j/two-of-one-name-.json') 
# holder and reader
h=load('j3/shared-of-plain-u32.json'); w('u32shared',h)
t=load('j/text-plain--used.json'); w('text',t); x=D(t); S(x)[0]['shared']=True; w('textshared',x)
x=D(t); S(x).append({'name':'H','ty':{'static':{'target':'str'}},'init':{'address':{'x':'LOG'}},'mutable':False}); 
p=x['program']; w('hold',x); y=D(x); S(y)[0]['shared']=True; w('holdshared',y)
