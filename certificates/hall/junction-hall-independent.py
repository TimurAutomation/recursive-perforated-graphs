"""Independent literal fine-grid graph / all-corner conditional exhaustive replay.
The producer is used only as the compared implementation. Independent
port enumeration and direct mincut from actual neighborhood constraints.
Also compare actual full original MILP solutions for larger framed controls."""
import sys,json,hashlib,itertools as I,importlib.util,random
from pathlib import Path
from collections import defaultdict
import numpy as np
import networkx as nx
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
def read(p,h):
 raw=Path(p).read_bytes();assert hashlib.sha256(raw).hexdigest()==h
 return raw
raw=read(sys.argv[1],'4580a67eecc7310be83f2ffd3a0c4a6950e1072390856c66e5df244c003c8726')
base=json.loads(raw)
spec=importlib.util.spec_from_file_location('compared',sys.argv[2]);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def original(H):
 V=sorted((3*x+a,3*y+b) for x,y in H for a,b in I.product(range(3),repeat=2) if (a,b)!=(1,1))
 ix={v:i for i,v in enumerate(V)}
 E={(i,ix[(x+dx,y+dy)]) for i,(x,y) in enumerate(V) for dx,dy in ((1,0),(0,1)) if (x+dx,y+dy) in ix}
 adj=[set() for _ in V]
 for a,b in E:adj[a].add(b);adj[b].add(a)
 K=[i for i,(x,y) in enumerate(V) if x%3!=1 and y%3!=1];P=sorted(set(range(len(V)))-set(K))
 return V,E,adj,K,P
def lab(V,C):
 d={(0,0):0,(2,0):1,(2,2):2,(0,2):3}
 return {(V[i][0]//3,V[i][1]//3,d[V[i][0]%3,V[i][1]%3]) for i in C}
def compare(H,V,C,ind,opt):
 r=m.solve(H,lab(V,C),ind)
 assert (r is None)==(opt is None),(H,C,ind,opt,r)
 if r is not None:
  assert r['cost']==opt,(H,C,ind,opt,r)
  assert r['hall_deficiency']==r['free_B']-r['matching']
  m.verify(H,r['witness'],ind)
  actual={V.index(tuple(p)) for p in r['witness']}
  assert actual&{i for i,p in enumerate(V) if p[0]%3!=1 and p[1]%3!=1}==set(C)
 return r
def brute(H):
 V,E,adj,K,P=original(H);n=len(V);full=(1<<n)-1
 def masks(L):
  S=np.arange(1<<len(L),dtype=np.int64);chosen=np.zeros(len(S),dtype=np.int64);cov=chosen.copy();nb=chosen.copy();sizes=chosen.copy()
  for j,i in enumerate(L):
   take=(S>>j&1)!=0
   chosen[take]|=1<<i
   neigh=sum(1<<k for k in adj[i]);cov[take]|=neigh|1<<i;nb[take]|=neigh;sizes[take]+=1
  return chosen,cov,nb,sizes
 Kc,Kd,Kn,Ks=masks(K);Pc,Pd,Pn,Ps=masks(P)
 pind=(Pc&Pn)==0;globalmin=[10000,10000];counts=[0,0]
 for j in range(len(Kc)):
  C={i for i in K if int(Kc[j])>>i&1}
  good=(Pd|Kd[j])==full
  for ind in (0,1):
   g=good if not ind else good&pind&((Pc&Kn[j])==0)&((Kc[j]&Kn[j])==0)
   val=int(Ks[j]+min(Ps[g])) if np.any(g) else None
   compare(H,V,C,ind,val)
   if val is not None:counts[ind]+=1;globalmin[ind]=min(globalmin[ind],val)
 return {'H':sorted(H),'minima':globalmin,'feasible':counts,'labels':len(Kc)}
# Independent min-cut built directly from original literal graph constraints.
# Nodes on parity side 0/1 are obtained by bipartite graph coloring of
# port demand/forbidden graph, not by producer coarse parity.
def cut(H,C,ind):
 V,E,adj,K,P=original(H);C=set(C);P=set(P)
 if ind and any(adj[v]&C for v in C):return None
 pos=set();neg=set();ones=set();zeros=set()
 for v in range(len(V)):
  if v in C or adj[v]&C:continue
  Q=(adj[v]|{v})&P
  if len(Q)==0:return None
  if len(Q)==1:ones|=Q
  elif len(Q)==2:pos.add(tuple(sorted(Q)))
  else:raise AssertionError(Q)
 if ind:
  zeros={p for p in P if adj[p]&C}
  neg={tuple(sorted((a,b))) for a,b in E if a in P and b in P}
 G=nx.Graph();G.add_nodes_from(P);G.add_edges_from(pos|neg)
 color=nx.bipartite.color(G)
 inf=len(P)+1;D=nx.DiGraph();D.add_nodes_from(P|{-1,-2})
 def add(a,b,c):
  if D.has_edge(a,b):D[a][b]['capacity']+=c
  else:D.add_edge(a,b,capacity=c)
 # y= x on color0, y=1-x on color1. Source side means y=1.
 for v in P:add(v,-2,1) if color[v]==0 else add(-1,v,1)
 for a,b in pos|neg:
  if color[a]:a,b=b,a
  if tuple(sorted((a,b))) in pos:add(b,a,inf)
  if tuple(sorted((a,b))) in neg:add(a,b,inf)
 for v in ones:add(-1,v,inf) if color[v]==0 else add(v,-2,inf)
 for v in zeros:add(v,-2,inf) if color[v]==0 else add(-1,v,inf)
 val,(L,R)=nx.minimum_cut(D,-1,-2)
 if val>=inf:return None
 S=C|{v for v in P if (v in L)^bool(color[v])}
 assert len(S)==len(C)+val
 assert all(v in S or adj[v]&S for v in range(len(V)))
 if ind:assert all(not adj[v]&S for v in S)
 return len(S)
def original_milp(H,ind):
 V,E,adj,K,P=original(H);n=len(V);M=lil_matrix((n+(len(E) if ind else 0),n));lo=np.ones(M.shape[0]);hi=np.full(M.shape[0],np.inf)
 for v in range(n):
  for u in adj[v]|{v}:M[v,u]=1
 if ind:
  for j,(a,b) in enumerate(E,n):M[j,a]=M[j,b]=1;lo[j]=0;hi[j]=1
 z=milp(np.ones(n),integrality=np.ones(n),bounds=Bounds(0,1),constraints=LinearConstraint(M.tocsc(),lo,hi),options={'time_limit':6})
 assert z.x is not None and z.status in (0,1)
 S={i for i,x in enumerate(z.x) if x>.5}
 assert all(v in S or adj[v]&S for v in range(n))
 if ind:assert all(not adj[v]&S for v in S)
 C=S&set(K)
 val=cut(H,C,ind);assert val is not None and val<=len(S)
 r=compare(H,V,C,ind,val)
 if z.status==0:assert val==len(S)
 return {'mode':'independent' if ind else 'ordinary','solver_status':int(z.status),'original_witness_size':len(S),'conditional_exact':val,'matching':r['matching'],'forced':r['forced'],'corners':r['corners'],'reachability_edges':r['reachability_edges']}
rows=[]
for row in base['rows']:
 H=set(map(tuple,row['H']));a=brute(H)
 assert a['minima']==[r['cost'] for r in row['minima']] and a['feasible']==row['feasible'];rows.append(a)
print('exhaustive all-label original fine masks PASS',flush=True)
rng=random.Random(291775);larger=[]
def frame(w,h):return {(x,y) for x in range(w) for y in range(h) if x in (0,w-1) or y in (0,h-1)}
# Actual beyond old 5x5, old explicit nonzero-gap module.
H1=frame(6,6)|{(1,1),(2,2),(4,1),(4,2),(2,4),(3,4),(4,4)}
H2=frame(7,8)|{(1,2),(2,2),(2,4),(3,2),(3,3),(3,4),(3,5),(4,3),(4,4)}
H3={(x,y) for x in range(9) for y in range(9)}-{(6,1),(5,2),(7,2)}
for H in (H1,H2,H3):
 V,E,adj,K,P=original(H);N=0;feasible=[0,0]
 for k in range(20):
  C=set()
  for i in rng.sample(K,len(K)):
   if rng.random()<(.2+.03*(k%10)) and not adj[i]&C:C.add(i)
  for ind in (0,1):
   v=cut(H,C,ind);compare(H,V,C,ind,v);N+=1;feasible[ind]+=v is not None
 result={'blocks':len(H),'literal_cut_cases':N,'feasible':feasible,'original_MILP':[original_milp(H,i) for i in (0,1)]}
 larger.append(result);print(result,flush=True)
out={'result':'PASS','original_exhaustive':rows,'larger_actual_masks':larger,'scope':'Every corner label on four small masks exact exhaustive original port subsets; larger actual masks independent literal graph mincut and full original MILP witness comparison. Universal theorem follows analytic implication/matching equivalence, not finite tests or MILP status.'}
Path('junction-hall-independent.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps(out))
