"""Junction labels and Hall reachability formula, arbitrary eight-ring masks.
Eliminate all port choices by exact maximum matching, construct witness.
Original full-vertex comparisons are a separate independent verifier."""
from itertools import product
from collections import defaultdict,deque
from pathlib import Path
import json
CORNERS=((0,0),(2,0),(2,2),(0,2))
PORTS=((1,0),(2,1),(1,2),(0,1))
DIR=((0,-1),(1,0),(0,1),(-1,0))
def build(H):
 H=set(H);P={(a,b,d) for a,b in H for d in range(4)}
 K={(a,b,k) for a,b in H for k in range(4)}
 # Corner k precedes port k; port k incident to corners k and k+1.
 def cpt(c):
  a,b,k=c;u,v=CORNERS[k];return 3*a+u,3*b+v
 def ppt(p):
  a,b,d=p;u,v=PORTS[d];return 3*a+u,3*b+v
 junction=defaultdict(set)
 for c in K:
  a,b,k=c;u,v=CORNERS[k];junction[a+u//2,b+v//2].add(c)
 cp={c:set() for c in K}
 for J in junction.values():
  for c in J:
   for q in J:
    if sum(abs(x-y) for x,y in zip(cpt(c),cpt(q)))==1:cp[c].add(q)
 opp={}
 for a,b,d in P:
  dx,dy=DIR[d];q=(a+dx,b+dy,(d+2)%4)
  if q in P:opp[a,b,d]=q
 def side(p):a,b,d=p;return (a+b+d)%2
 return P,K,junction,cp,opp,side,cpt,ppt
def reach(G,S):
 R=set(S);Q=list(R)
 while Q:
  for v in G.get(Q.pop(),()):
   if v not in R:R.add(v);Q.append(v)
 return R
def matching(B,A,E):
 # Augmenting paths; return max matching and Konig cover.
 MA={};MB={}
 def augment(b,seen):
  for a in sorted(E[b]):
   if a in seen:continue
   seen.add(a)
   if a not in MA or augment(MA[a],seen):
    MA[a]=b;MB[b]=a;return True
  return False
 for b in sorted(B):augment(b,set())
 # Alternating reach from unmatched B via nonmatching edges.
 X=set(B)-set(MB);Y=set();Q=list(X)
 while Q:
  b=Q.pop()
  for a in E[b]-{MB.get(b)}:
   if a in Y:continue
   Y.add(a)
   if a in MA and MA[a] not in X:X.add(MA[a]);Q.append(MA[a])
 Z=(set(B)-X)|Y
 assert len(Z)==len(MA)
 assert all(b in Z or a in Z for b in B for a in E[b])
 return len(MA),Z,X,Y
def solve(H,C,ind):
 P,K,J,cp,opp,side,cpt,ppt=build(H);C=set(C);assert C<=K
 if ind and any(cp[c]&C for c in C):return None
 G={p:set() for p in P};R={p:set() for p in P};F=[set(),set()]
 def arc(a,b):
  assert side(a)!=side(b)
  G[a].add(b);R[b].add(a)
 def unary(p,value):F[value^side(p)].add(p)
 def clause(a,b,positive):
  assert side(a)!=side(b)
  if side(a):a,b=b,a
  if positive:arc(b,a)
  else:arc(a,b)
 for a,b,d in P:
  p=(a,b,d);cs={(a,b,d),(a,b,(d+1)%4)}
  if not cs&C:
   if p in opp:clause(p,opp[p],True)
   else:unary(p,1)
  elif ind:unary(p,0)
  if ind and p in opp:clause(p,opp[p],False)
 for a,b,k in K-C:
  c=(a,b,k)
  if not cp[c]&C:clause((a,b,k),(a,b,(k-1)%4),True)
 F1=reach(G,F[1]);F0=reach(R,F[0])
 if F1&F0:return None
 U=P-F1-F0;A={p for p in U if side(p)==0};B=U-A
 G0={p:G[p]&U for p in U}
 E={b:reach(G0,{b})&A for b in B}
 m,Z,X,Y=matching(B,A,E)
 # F1 union forward closure of B vertices left out of min cover.
 T=F1|reach(G0,B-Z)
 Q={p for p in P if (p in T)^bool(side(p))}
 forced=sum(side(p)==0 for p in F1)+sum(side(p)==1 for p in F0)
 assert len(Q)==forced+m
 assert all(G[p]<=T for p in T) and F[1]<=T and not(F[0]&T)
 S={cpt(c) for c in C}|{ppt(p) for p in Q}
 return {'cost':len(C)+forced+m,'corners':len(C),'forced':forced,'matching':m,'free_A':len(A),'free_B':len(B),'hall_deficiency':len(X)-len(Y),'reachability_edges':sum(map(len,E.values())),'witness':sorted(S),'selected_ports':sorted(Q)}
def verify(H,S,ind):
 V={(3*a+i,3*b+j) for a,b in H for i,j in product(range(3),repeat=2) if (i,j)!=(1,1)}
 S=set(map(tuple,S));assert S<=V
 for x,y in V:
  hit={(x+dx,y+dy) for dx,dy in DIR}&S
  assert (x,y) in S or hit
  if ind and (x,y) in S:assert not hit
def all_corners(H):
 P,K,*_=build(H);K=sorted(K)
 for mask in range(1<<len(K)):yield {c for i,c in enumerate(K) if mask>>i&1}
def main():
 rows=[]
 for H in ({(0,0)},{(0,0),(1,0)},{(0,0),(1,0),(1,1)},{(0,0),(1,0),(2,0)}):
  vals=[None,None];feasible=[0,0];tested=0
  for C in all_corners(H):
   tested+=1
   for ind in (0,1):
    r=solve(H,C,ind)
    if r is not None:
     verify(H,r['witness'],ind);feasible[ind]+=1
     if vals[ind] is None or r['cost']<vals[ind]['cost']:vals[ind]=r
  rows.append({'H':sorted(H),'labels':tested,'feasible':feasible,'minima':vals})
 out={'result':'PASS','rows':rows,'scope':'Exact arbitrary-mask structural formula via junction labels, forced implications and Hall matching; finite small all-label tests, no width bound or raw transfer used.'}
 Path('junction-hall-defect.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
 print(json.dumps({'result':'PASS','rows':[{'H':r['H'],'labels':r['labels'],'feasible':r['feasible'],'minima':[v['cost'] for v in r['minima']]} for r in rows]}))
if __name__=='__main__':main()
