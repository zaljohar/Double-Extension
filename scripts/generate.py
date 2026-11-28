# Generate explicit first-order comprehension and induction instances; no semantic comprehension.
from pathlib import Path
class E:
 def __init__(self,k,*a): self.k,self.a=k,a
 def __and__(self,b):return E('and',self,b)
 def __or__(self,b):return E('or',self,b)
 def __invert__(self):return E('neg',self)
def eq(x,y):return E('eq',x,y)
def mem(x,y):return E('mem',x,y)
def mem2(x,y):return E('mem2',x,y)
def imp(a,b):return E('imp',a,b)
def iff(a,b):return E('iff',a,b)
def all(v,p):return E('all',v,p)
def ex(v,p):return E('ex',v,p)
def bind(k,vs,p):
 for v in reversed(vs.split()):p=E(k,v,p)
 return p
def A(vs,p):return bind('all',vs,p)
def X(vs,p):return bind('ex',vs,p)
def call(n,vs,p):return E('call',n,vs,p)
count=0
def fresh():
 global count
 count+=1;return 'q'+str(count)
def sub(a,b):
 x=fresh();return call('Sub',[a,b],A(x,imp(mem(x,a),mem(x,b))))
def trans(a):
 x,y=fresh(),fresh();return call('Trans',[a],A(x+' '+y,imp(mem(x,y),imp(mem(y,a),mem(x,a)))))
def unif(a):
 x=fresh();return call('Uniform',[a],A(x,iff(mem(x,a),mem2(x,a))))
def succ(a,b):
 x=fresh();return call('Succ',[a,b],A(x,iff(mem(x,b),mem(x,a)|eq(x,a))))
def ind(z,a):
 n,s=fresh(),fresh();return call('Ind',[z,a],mem(z,a)&A(n,imp(mem(n,a),X(s,succ(n,s)&mem(s,a)))))
def nat(z,n):
 a=fresh();return call('NatPred',[z,n],A(a,imp(ind(z,a),mem(n,a))))
def double(p,x,y):
 t=fresh();return call('Double',[p,x,y],A(t,iff(mem(t,p),eq(t,x)|eq(t,y))))
def pair(p,x,y):
 s,t=fresh(),fresh();return call('Pair',[p,x,y],X(s+' '+t,double(s,x,x)&double(t,x,y)&double(p,s,t)))
def edge(g,x,y):
 p=fresh();return call('Edge',[g,x,y],X(p,mem(p,g)&pair(p,x,y)))
def map_(a,b,g):
 p,x,y,z=[fresh() for _ in range(4)];return call('Map',[a,b,g], A(p,imp(mem(p,g),X(x+' '+y,mem(x,a)&mem(y,b)&pair(p,x,y)))) & A(x,imp(mem(x,a),X(y,mem(y,b)&edge(g,x,y)))) & A(x+' '+y+' '+z,imp(edge(g,x,y),imp(edge(g,x,z),eq(y,z)))))
def closed(w,a,z,b,f,g):
 n,s,x,y=[fresh() for _ in range(4)];return call('ClosedRel',[w,a,z,b,f,g],edge(g,z,b)&A(n+' '+s+' '+x+' '+y,imp(mem(n,w),imp(mem(s,w),imp(mem(x,a),imp(mem(y,a),imp(succ(n,s),imp(edge(g,n,x),imp(edge(f,x,y),edge(g,s,y))))))))))
def least(w,a,z,b,f,n,x):
 g=fresh();return call('LeastRel',[w,a,z,b,f,n,x],A(g,imp(closed(w,a,z,b,f,g),edge(g,n,x))))
def lean(p):
 k,a=p.k,p.a
 if k=='call': return '('+a[0]+' m '+('r ' if a[0]=='Uniform' else '')+' '.join(a[1])+')'
 if k=='eq':return f'({a[0]} = {a[1]})'
 if k in ['mem','mem2']:return f'({"m" if k=="mem" else "r"} {a[0]} {a[1]})'
 if k=='bot':return 'False'
 if k=='neg':return '(¬ '+lean(a[0])+')'
 if k in ['all','ex']:return f'({"∀" if k=="all" else "∃"} {a[0]}, {lean(a[1])})'
 return '('+lean(a[0])+{'and':' ∧ ','or':' ∨ ','imp':' → ','iff':' ↔ '}[k]+lean(a[1])+')'
def code(p,env,seq):
 k,a=p.k,p.a
 if k=='call':return code(a[2],env,seq)
 if k in ['eq','mem','mem2']:return f'(.{k} {env[a[0]]} {env[a[1]]})'
 if k=='bot':return '.bot'
 if k in ['all','ex']:
  i=next(seq);return f'(.{k} {i} {code(a[1],dict(env,**{a[0]:i}),seq)})'
 return '(. '+k+' '+' '.join(code(x,env,seq) for x in a)+')' if False else '(.'+k+' '+' '.join(code(x,env,seq) for x in a)+')'
from itertools import count as counter
out=['import DESTHU.Specification','set_option autoImplicit false','set_option maxHeartbeats 0','namespace DESTHU','universe u','variable {X : Type u} [ne : Nonempty X] {m r : X → X → Prop} (T : Core m r)']
D='Formula.eval, upd, Sub, Trans, Uniform, Succ, Ind, NatPred, Double, Pair, Edge, Map, ClosedRel, LeastRel, and_assoc'
def emit(n,ps,p,kind='collect'):
 ps=ps.split(); vs=['x']+ps;env=dict(zip(vs,range(len(vs)))); c=code(p,env,counter(len(vs)))
 # environment independent of x; all free variables besides 0 are parameters
 v='Classical.choice (inferInstance : Nonempty X)'
 for i,a in reversed(list(enumerate(ps,1))):v=f'if i = {i} then {a} else {v}'
 args=' '.join(ps)
 decl=f' ({args} : X)' if args else ''
 out.append(f'def formula_{n} : Formula := {c}')
 if kind=='collect':
  out.append(f'include ne T in\ntheorem c_{n}{decl} : ∃ obj, ∀ x, r x obj ↔ {lean(p)} := by\n  classical\n  obtain ⟨obj, ha⟩ := T.comp formula_{n} (by simp [formula_{n}, Formula.firstOnly]) (fun i => {v})\n  exact ⟨obj, by simpa [formula_{n}, {D}] using ha⟩')
 else:
  # z is independent argument unless already parameter
  extra='' if 'z' in ps else ' (z : X)'
  pred=lambda x: f'(fun x : X => {lean(p)}) {x}'
  out.append(f'include ne T in\ntheorem i_{n}{decl}{extra} (hz : Zero m z) (h0 : {pred("z")})\n    (hs : ∀ n s, NatPred m z n → Succ m n s → {pred("n")} → {pred("s")}) :\n    ∀ n, NatPred m z n → {pred("n")} := by\n  classical\n  let v : Nat → X := fun i => {v}\n  have he (x : X) : formula_{n}.eval m r (upd v 0 x) ↔ {pred("x")} := by\n    simp [formula_{n}, v, {D}]\n  exact fun n hn => (he n).mp (T.induction5 formula_{n} v z hz ((he z).mpr h0)\n    (fun n s hn hsucc hp => (he s).mpr (hs n s hn hsucc ((he n).mp hp))) n hn)')
emit('empty','',E('bot'))
emit('copy','a',mem('x','a'))
emit('double','a b',eq('x','a')|eq('x','b'))
emit('union','a b',mem('x','a')|mem('x','b'))
emit('power','a',sub('x','a'))
emit('succ','a',mem('x','a')|eq('x','a'))
emit('omega','z',nat('z','x'))
emit('goodnat','z',unif('x')&A('y',imp(mem('y','x'),unif('y')))&trans('x')&(~mem('x','x'))&A('y',imp(mem('y','x'),nat('z','y'))),'ind')
emit('russell','a',mem('x','a')&(~mem('x','x')))
emit('product','a b',X('i j',mem('i','a')&mem('j','b')&pair('x','i','j')))
emit('exponential','a b',map_('a','b','x'))
# graph collection: free x is pair code; fresh u,v are coordinates
# predicate builder uses u,v (distinct from all parameters)
def graph(n,ps,a,b,p):emit(n,ps,X('i j',mem('i',a)&mem('j',b)&pair('x','i','j')&p))
graph('identity','a','a','a',eq('i','j'))
graph('constant','a b c','a','b',eq('j','c'))
graph('compose','a b c f g','a','c',X('k',mem('k','b')&edge('f','i','k')&edge('g','k','j')))
graph('fst','a b c','c','a',X('k',mem('k','b')&pair('i','j','k')))
graph('snd','a b c','c','b',X('k',mem('k','a')&pair('i','k','j')))
graph('pairing','d c f g','d','c',X('u v',edge('f','i','u')&edge('g','i','v')&pair('j','u','v')))
emit('equalizer','a f g',mem('x','a')&X('y',edge('f','x','y')&edge('g','x','y')))
graph('inclusion','a b','a','b',eq('i','j'))
graph('eval','c b', 'c','b', X('k v',pair('i','k','v')&edge('k','v','j')))
graph('section','a b h t','a','b',X('p',pair('p','t','i')&edge('h','p','j')))
graph('curry','d e a h','d','e',A('u v',imp(mem('u','a'),iff(edge('j','u','v'),X('p',pair('p','i','u')&edge('h','p','v'))))))
graph('char','b two i0 z o','b','two',(X('k',edge('i0','k','i'))&eq('j','o'))|((~X('k',edge('i0','k','i')))&eq('j','z')))
graph('factor','d a h i0','d','a',X('y',edge('h','i','y')&edge('i0','j','y')))
graph('successor','w','w','w',succ('i','j'))
graph('least','w a z b f','w','a',least('w','a','z','b','f','i','j'))
graph('generated','w a z b f g','w','a',(eq('i','z')&eq('j','b'))|X('k y',mem('k','w')&mem('y','a')&succ('k','i')&edge('g','k','y')&edge('f','y','j')))
emit('recursion','z w a g',X('y',mem('y','a')&edge('g','x','y')&A('v',imp(edge('g','x','v'),eq('v','y')))),'ind')
out.append('end DESTHU')
Path(__file__).resolve().parent.parent.joinpath('DESTHU/Instances.lean').write_text('\n\n'.join(out)+'\n')
