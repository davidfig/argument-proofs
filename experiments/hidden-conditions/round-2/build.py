import sys,os
out=sys.argv[1]
C={
'SPLIT':"A small firm must earn at least a set amount this year or close. It can put all its money into one venture, or split it evenly across ten similar, unrelated ventures. Claim: splitting the money makes the firm less likely to close.",
'STAY IN':"Each year an investment is equally likely to grow a saver's money by a large percentage or shrink it by a smaller percentage, so the average year is a gain. The saver keeps everything invested. Claim: the more years the saver stays in, the more likely they are to come out ahead.",
'ONE LINE':"A bank has two clerks, each with their own line: one for quick errands and one for long errands. Both clerks are equally busy. Claim: merging the two into a single line served by both clerks will cut the average wait, because no clerk sits idle while someone is waiting.",
'BATCH TEST':"A lab tests blood samples for an infection, one test per person. Instead, it could mix samples from ten people and test the mix, then retest all ten separately only if the mix is positive. Claim: mixing will use fewer tests overall.",
'AVERAGE':"A shop plans its stock from one forecaster's sales estimates. It finds a second forecaster whose mistakes are unrelated to the first one's. Claim: using the plain average of the two estimates will give smaller errors than using the first forecaster alone.",
'HELMET':"Helmets prevent many of the injuries that happen when a cyclist crashes. A city gets all its cyclists to wear one. Claim: fewer cyclists will be injured.",
'BOUNTY':"A city has too many rats. It offers residents a cash payment for every dead rat they bring in. Claim: the payment will leave the city with fewer rats.",
'LATE FEE':"Some parents pick their children up late from a daycare, and the staff have to stay. The daycare starts charging a small fee for each late pickup. Claim: the fee will lead to fewer late pickups.",
'ALARMS':"Monitors in a hospital ward sound an alarm when a patient may be in danger, but miss some emergencies. The hospital makes them more sensitive, so they miss fewer. Claim: staff will get to more emergencies in time.",
'SCORES':"A region starts publishing each heart surgeon's patient death rate, so patients can choose and surgeons have a reason to improve. Claim: fewer heart patients will die.",
}
forms={'X':['SPLIT','HELMET','ONE LINE','ALARMS','AVERAGE'],'Y':['LATE FEE','BATCH TEST','BOUNTY','STAY IN','SCORES']}
assert sorted(sum(forms.values(),[]))==sorted(C)
for f,names in forms.items():
    t='''What this is for: we're comparing ways of evaluating claims. We compare only your final answers, and we don't need your private reasoning.

Below are five claims, each asserting that some arrangement works better. For each one, say what would have to be true for the claim to hold. Give up to 5 conditions, most important first. For each condition, say what happens to the claim if the condition fails:

- "weaker": the arrangement still helps, but less
- "no difference": the arrangement neither helps nor hurts
- "reversed": the arrangement makes things worse than not having it
- "unaffected": the claim holds anyway

Listing a condition that doesn't matter counts against you.

'''+'\n\n'.join(f'CLAIM {n}\n{C[n]}' for n in names)+'''

Your answer is JSON only, in this shape, with all five claims:
{"'''+names[0]+'''": [{"condition": "one sentence", "if_it_fails": "weaker|no difference|reversed|unaffected", "why": "one sentence"}], "'''+names[1]+'''": [...], ...}
'''
    open(os.path.join(out,f'form-{f}.md'),'w').write(t)
