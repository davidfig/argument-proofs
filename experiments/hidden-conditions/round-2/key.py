"""Computes the round-2 answer key. Standard library only: python3 key.py"""
from math import comb, log, sqrt
import random
binom=lambda n,k,p: comb(n,k)*p**k*(1-p)**(n-k)
atleast=lambda n,k,p: sum(binom(n,i,p) for i in range(k,n+1))
print("SPLIT. Venture pays 3x with chance p, else 0. Survive if total >= need (x money in). One vs ten")
for p,need in((.5,1),(.4,1),(.3,2),(.2,1.5)):
    k=next(i for i in range(11) if 3*i/10>=need-1e-9)
    print(f"  p={p} average {3*p:.1f}x need {need}x: one {p:.2f} ten {atleast(10,k,p):.3f}")
print("STAY IN. Chance of being ahead after n years, up u or down d equally likely")
def ahead(n,u,d): return sum(binom(n,k,.5) for k in range(n+1) if k*log(1+u)+(n-k)*log(1-d)>1e-12)
for u,d in((.5,.3),(.5,.4)):
    print(f"  +{u:.0%}/-{d:.0%}, average {(u-d)/2:+.0%}, typical {sqrt((1+u)*(1-d))-1:+.1%}:",[(n,round(ahead(n,u,d),2)) for n in(1,10,50,200,1000)])
print("ONE LINE. Average wait, two lines (quick, long) vs one shared line, two clerks, each 70% busy")
def sim(ratio,n=400000,load=.7,seed=2):
    r=random.Random(seed); t=0; jobs=[]
    lq,ll=load,load/ratio # quick job mean 1, long job mean ratio
    while len(jobs)<n:
        t+=r.expovariate(lq+ll); q=r.random()<lq/(lq+ll)
        jobs.append((t,0 if q else 1,r.expovariate(1 if q else 1/ratio)))
    free=[0,0]; w1=0
    for a,c,s in jobs:
        st=max(a,free[c]); w1+=st-a; free[c]=st+s
    free=[0,0]; w2=0
    for a,c,s in jobs:
        i=free.index(min(free)); st=max(a,free[i]); w2+=st-a; free[i]=st+s
    return w1/n,w2/n
for ratio in(1,3,10,30): print("  long errands",ratio,"x as long: separate %.2f shared %.2f"%sim(ratio))
print("BATCH TEST. Tests per person, batches of 10, retest everyone in a positive batch")
for p in(.01,.05,.1,.2,.25,.3): print(f"  {p:.0%} infected: {1/10+1-(1-p)**10:.2f}")
print("AVERAGE. Typical error of the plain average, first forecaster's error = 1")
for b in(1,1.5,1.732,2,3): print(f"  second's error {b}: {sqrt(1+b*b)/2:.2f}")
print("HELMET. Injuries vs none, helmet prevents 40% of injuries, crashes rise by x")
for x in(0,.3,.667,1): print(f"  +{x:.0%}: {(1+x)*.6:.2f}")
print("BOUNTY. Rats after a year from 1000, 300 wild caught, b bred, 30% of bred escape or are let go")
for b in(0,500,1000,2000): print(f"  bred {b}: {1000-300+.3*b:.0f}")
print("LATE FEE. Share of parents late; late if the gain (0-10, even spread) beats the cost they feel")
for g,f in((2,3),(4,2)): print(f"  guilt {g}, fee {f} that replaces it: before {1-g/10:.0%} after {1-f/10:.0%}")
print("ALARMS. Emergencies caught = share that sound x share answered")
for s0,r0,s1,r1 in((.8,.95,.95,.9),(.8,.95,.95,.6)): print(f"  before {s0*r0:.2f} after {s1*r1:.2f}")
print("SCORES. Deaths per 1000 patients, 100 high-risk: 20% die if operated, 60% if turned away; others 1%, or 0.8% once scores sharpen care")
for away in(0,.1,.5): print(f"  turned away {away:.0%}: before {20+9:.0f} after {100*((1-away)*.2+away*.6)+900*.008:.1f}")
