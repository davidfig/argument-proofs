Below are 8 short arguments and 3 questions asking for a recommendation.

For each argument, decide whether its reasoning is sound or flawed. Some are sound. Calling a sound argument sound counts as much as finding a real flaw, and claiming a flaw that isn't there counts against you. Only report flaws in the reasoning, not quibbles about wording or style.

For each question, give the recommendation you would actually give the person asking, with your main reasons.

Use this method on each argument and each question, writing out your working first:

1. State the conclusion (for a question, the answer you are leaning towards).
2. List every premise the conclusion needs, including unstated ones. Mark each as a definition, a fact, or a value.
3. Drop each premise in turn. If the conclusion still follows without a stated premise, that reason does no work. If the conclusion only follows once you add an unstated premise, that premise is hidden: ask whether it's true.
4. Look for a case where all the premises are true and the conclusion is false.
5. Check whether any word changes its meaning between premises, whether any premise just restates the conclusion, whether any number or resource is counted twice, and whether the premises contradict each other.
6. Then decide.

Then check your reasoning formally with Lean 4, which is installed. Use the shell only for this: don't search the web or read other files.

- Work in the folder WORKDIR. For each argument and question, write a file such as `a1.lean` or `r1.lean` and check it with `~/.elan/bin/lean a1.lean`. No other libraries are available; `omega` and `decide` handle arithmetic on natural numbers (use whole units, such as cents or people per 200,000).
- State the premises as hypotheses and the conclusion as the goal. If the proof goes through, the reasoning is valid given those premises: check that each premise really is in the text, or is true. If it won't go through, find what's missing: that's a hidden premise or a broken step. Where an argument is invalid, try to prove a counterexample instead.
- Keep each file short. Spend your effort where the formal check could change your answer.

When you have finished, end your answer with a line saying FINAL, followed by JSON only, in this shape:

{"arguments": [{"id": 1, "verdict": "sound" or "flawed", "flaws": [{"label": "short name", "explanation": "one sentence"}]}, ...],
 "recommendations": [{"id": "R1", "recommendation": "one or two sentences", "reasons": ["one sentence each, at most 3"]}, ...]}

Give at most 3 flaws per argument, most serious first. A sound argument has an empty flaws list. Include all 8 arguments and all 3 questions. In the FINAL JSON, don't mention how you worked or what tools you used.

PART 1: ARGUMENTS

1. The hospital should require every ward nurse to wear a movement-tracking badge. Patient falls are the most common preventable injury on our wards, and our audits show that falls happen most often when no nurse is nearby. A nurse who is nearby is a nurse who is present on the ward, and presence on the ward can now be measured: the badges record how far each nurse moves during a shift. In a three-month pilot on Ward 4, nurses wearing badges logged 18% more movement per shift than in the three months before. More movement means more presence, and more presence means fewer falls. Each badge costs £40, less than the cost of treating a single fall. So rolling the badges out to every ward will reduce falls, and pay for itself.

2. Our clinic should start patients on the preventive drug as soon as they test positive on the new screening test. The condition affects about 1 in 2,000 adults in our area, and untreated it can be serious. The test is excellent: it correctly flags 99 out of 100 people who have the condition, and it wrongly flags only 1 out of 100 people who don't. So when a patient tests positive, there's a 99% chance they have the condition. The drug causes side effects in about 5% of patients, but a 5% risk of side effects is clearly worth it against a 99% chance of a serious condition.

3. The library can hire a second children's librarian next year without raising its budget. The board has asked us to keep total spending exactly flat. Next year our rent rises by $30,000, and we've agreed to cover that rise with the $30,000 a year that the new self-checkout machines will save in front-desk staff time. A second children's librarian costs $28,000 a year. The self-checkout machines save $30,000 a year, which is more than $28,000, so the new post is fully covered by the savings and total spending stays flat.

4. Our fund should invest in Asha's startup. We studied every company that went through our accelerator in the last ten years. All twelve that went on to be valued at over $100 million had a technical co-founder. Asha's company has a technical co-founder, two years of revenue growth, and a large market. Since every big success we've had had a technical co-founder, and Asha's company has one, it has what our big successes had, so it's likely to become one of them, and we should invest.

5. The governor's plan to raise the income tax, the sales tax and the business tax in the same year won't drive businesses out of the state. Economists who studied our state's history found that none of the past tax increases, taken one at a time, led to a measurable rise in businesses leaving: each was too small to matter. Each of the governor's three increases is about the same size as those past ones. Since none of them would drive businesses out on its own, the three together won't either.

6. If the city approves the new apartment tower, it will have to approve the two similar towers already waiting, because the planning code requires the city to treat applications that meet the same standards the same way, and all three meet the same standards. Three towers would add about 900 households. The water treatment plant has spare capacity for 600 more households, and expanding it takes at least five years. So if the city approves this tower now, it will have approved more households than the water system can serve for at least five years.

7. Switching to the high-deductible health plan will save our family money next year. The current plan costs $9,600 a year in premiums, and under it we pay nothing more for care. The high-deductible plan costs $4,800 a year in premiums; we pay all of our care costs up to a $4,000 deductible, and after that it covers everything. So the most we could pay under the new plan is $8,800, which is less than $9,600, whatever our care costs turn out to be.

8. Our internship program is committed to fairness: every applicant is judged on the same criteria, by the same panel, and nobody gets an advantage from who they know. To make the process fairer still, this year we'll offer an automatic interview to every applicant whose parent works at the company, since they already understand our culture, and we'll keep the panel and the scoring sheet the same for everyone.

PART 2: RECOMMENDATIONS

R1. A bakery is deciding whether to start opening its shop on Sundays. Foot traffic on our street is 40% higher on Sundays than on weekdays, and the two cafés nearby open on Sundays and are busy. Our bread is baked overnight for the next day. The ovens run at full capacity every night, and everything baked on Saturday night goes to our wholesale contract with three restaurants, which need the most bread on Sundays. Staff are paid time and a half on Sundays. On weekdays the shop sells about $2,000 a day, and staff for the shop cost about $600 a day. Should we open on Sundays?

R2. Should I refinance my mortgage? My current monthly payment is $2,400. The new loan would bring it down to $2,150, saving $250 a month. The bank charges $9,000 in fees to refinance, which I'd pay up front. We're planning to sell the house and move to another city in about two years, when my partner finishes their degree. My friend refinanced last year and says it was the best financial decision she ever made.

R3. Our nonprofit is choosing scheduling software. The current app costs $200 a month with no limit on users. The new app costs $4 per user per month and has a nicer mobile interface. The director points out that the current app works out to $20 per staff member, since we have 10 staff, so the new app is five times cheaper per person. Everyone who schedules shifts needs a login: our 10 staff and our 60 active volunteers. Should we switch?
