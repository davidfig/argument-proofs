"""Computes the answer key. Standard library only: python3 key.py"""
from math import comb
from fractions import Fraction as F
import random
M=lambda p,n=13: sum(comb(n,k)*p**k*(1-p)**(n-k) for k in range(n//2+1,n+1))
print("A. paper money: single state vs Union (majority of 13)")
print("  independent, p=.25:",.25,round(M(.25),3))
print("  fully shared mood, p=.25: tie at .25")
print("  independent, p=.6:",.6,round(M(.6),3))
print("  shared push to .6 in 40% of cases, else 0: state .24, Union",round(.4*M(.6),3))
print("  Union <= state for every p<=1/2:",all(M(F(i,100))<=F(i,100) for i in range(51)))
print("B. fit characters: average fitness of the winner, by size of the pool")
random.seed(1)
def winner(n,noise):
    best=None
    for _ in range(n):
        m=random.gauss(0,1); s=m+noise()
        if best is None or s>best[0]: best=(s,m)
    return best[1]
gauss=lambda: random.gauss(0,1)
def fat(): # fame: heavy right tail (Pareto, index 1.5)
    return random.paretovariate(1.5)
for name,f in(("thin-tailed fame",gauss),("heavy-tailed fame",fat)):
    print("  ",name,[(n,round(sum(winner(n,f) for _ in range(r))/r,2)) for n,r in((3,40000),(10,20000),(100,6000),(1000,1500),(5000,500))])
print("C. second check: chance a bad law slips through; d=accuracy, c=cost of checking (benefit 1)")
for d,c in((.9,.1),(.9,.3),(.9,.5),(.8,.5)):
    print("  d",d,"c",c,"one check",round(1-d,3),"two, same effort",round((1-d)**2,3),"two, each relying on the other",round((c/d)**2,3))
print("D. sound members reform: expected corrupt members of 13, starting from 1 (apart: stays 1)")
for rho in(.5,.8,1,1.25,2):
    print("  reform/spread ratio",rho, 1 if rho==1 else round(13*(1-rho)/(1-rho**13),3))
