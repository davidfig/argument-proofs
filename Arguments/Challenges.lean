import Arguments.Core.Tools
import Arguments.Core.Record

/-! Objections to anything in the library, and what came of them. `scripts/library challenge` adds
one. An `.undecided` one is waiting for a person. -/

namespace Challenges

@[challenge] def c1 : Challenge where
  to := `Schools.high_spending_isnt_enough
  date := "2026-12-21"
  says := "The article claims more money doesn't improve results, and this swaps in a weaker claim. The weaker claim is also true of any spending at all."
  outcome := .upheld
  reply := "Right on both. The phrase now names the starting point, and the file says which claim the article's words make."

@[challenge] def c2 : Challenge where
  to := `Schools.NoWorseOffNoComplaint
  date := "2026-12-21"
  says := "It says it's about objecting to the change, and it's really about objecting to where you end up. A slave can accept the transfer and still object to slavery."
  outcome := .upheld
  reply := "Right. The description now says what the claim says, and it's limited to your own affairs. A complaint about a change can't be modelled yet."

@[challenge] def c3 : Challenge where
  to := `Schools.adding_hurts_nobody
  date := "2026-12-21"
  says := "\"Nobody loses\" is assumed, and the plan replaces how reading is taught, so somebody may lose."
  outcome := .upheld
  reply := "Right. The proof stands, but the file now says the assumption is in doubt."

@[challenge] def c4 : Challenge where
  to := `Schools.two_kinds_of_rigor
  date := "2026-12-21"
  says := "It takes \"merit\" to mean having to qualify. An open course with demanding marking rewards merit too."
  outcome := .upheld
  reply := "Right. The claim about merit is withdrawn."

@[challenge] def c5 : Challenge where
  to := `Schools.both_can_be_right
  date := "2026-12-21"
  says := "It shows only that better and separate can go together, which neither side denies. The critic says the plan does too little, and the model has no degrees."
  outcome := .upheld
  reply := "Right. The file now claims only that, and lists degrees of separation as something the model can't say."

@[challenge] def c6 : Challenge where
  to := `Phrases.LeftAloneUnlessAtLeast
  date := "2026-12-21"
  says := "A slave owned jointly by two kind people counts as free, because it takes both of them to act. If one kind owner makes a slave, two should too."
  outcome := .upheld
  reply := "David: a small number of people able to overrule you leaves you unfree, as slavery in the US shows. Two is now too few. Whether three is stays open."

@[challenge] def c7 : Challenge where
  to := `Ideas.Free.everyone_free_at_any_size
  date := "2026-12-21"
  says := "It was described as showing that a republic can be free and large. It models one referendum, and a system with districts fails its own test of an equal say."
  outcome := .upheld
  reply := "Right. It now claims only what it shows, for a society that votes on everything shared."

@[challenge] def c8 : Challenge where
  to := `Phrases.HasAnEqualSayInSharedAffairs
  date := "2026-12-21"
  says := "It allows a rule where the side with fewer votes always wins."
  outcome := .upheld
  reply := "Right. More votes for something must now never hurt it."

@[challenge] def c9 : Challenge where
  to := `Phrases.NobodyCouldInterfere
  date := "2026-12-21"
  says := "It asks what anyone could do under today's rule, and never who could change the rule. An owner who frees you until tomorrow leaves you secure."
  outcome := .upheld
  reply := "Right, and `Freedom/Keeping.lean` reached the same place: once people keep the rule, nobody is secure. The phrase now says what it covers."

@[challenge] def c10 : Challenge where
  to := `Ideas.Free.power_alone_is_not_enough
  date := "2026-12-21"
  says := "It works only because the matters have no names. A definition could protect life because it's important, without saying whose it is."
  outcome := .upheld
  reply := "Right that ownership isn't the only way. The claim is now that something has to say which matters count."

@[challenge] def c11 : Challenge where
  to := `Phrases.WhoeverLosesTheirOwnCouldStopIt
  date := "2026-12-21"
  says := "A robber jailed after a fair trial loses control of their own life and can't stop it. By this line they're owned, not governed."
  outcome := .upheld
  reply := "Right. The line now allows for someone who took from others first, under a rule that binds everyone. Quarantine is left open."

@[challenge] def c12 : Challenge where
  to := `Answering.enough_is_nobody_could_interfere
  date := "2026-12-21"
  says := "The match was built in: every act counted as the person's own business, so it didn't match the phrase the argument uses."
  outcome := .upheld
  reply := "Right. It's now about the phrase itself, for everyone, and only counts what is a person's own affair."

@[challenge] def c13 : Challenge where
  to := `Answering.no_number_when_sizes_match
  date := "2026-12-21"
  says := "It only held because the example has as many owners as slaves. With one owner and three slaves, a number does tell them apart."
  outcome := .upheld
  reply := "Right. It now says so, with the counterexample beside it."

@[challenge] def c14 : Challenge where
  to := `Cases.aCourtThatNeverFails
  date := "2026-12-21"
  says := "The court has no judges, no delay and nobody able to overrule it. No real court is like that, and calling it a court hides that."
  outcome := .upheld
  reply := "Right. It's renamed, and says it's an ideal that real courts fall short of."

@[challenge] def c15 : Challenge where
  to := `Answering.without_allies_never
  date := "2026-12-21"
  says := "It says a minority can never stop anything, but a minority that others need as allies can."
  outcome := .upheld
  reply := "Right. It now covers only a group nobody joins, with the case of one ally beside it."

@[challenge] def c16 : Challenge where
  to := `Phrases.NobodysOwnCanBeTakenExceptByFairLaw
  date := "2026-12-21"
  says := "It lets through a prisoner who's guilty but only jailed for being a critic, since it asks what they did and not why they're the one in jail."
  outcome := .upheld
  reply := "Right. It now asks whether the system treats critics like anyone else."

@[challenge] def c17 : Challenge where
  to := `Phrases.OnlyJailsFor
  date := "2026-12-21"
  says := "The dissident only came out as wronged because everyone who hadn't taken from someone did. A drunk driver who hit nobody did too."
  outcome := .upheld
  reply := "Right. Knowingly endangering others is now on the list, and not paying your share is left open."

@[challenge] def c18 : Challenge where
  to := `Phrases.FairLaw
  date := "2026-12-21"
  says := "Requiring the rule to bind everyone meant that one person with immunity, like a monarch, made every robber wronged."
  outcome := .upheld
  reply := "Right. That condition is gone. What matters is whether critics are treated like anyone else."

@[challenge] def c19 : Challenge where
  to := `Prisoners.same_prisoner_different_system
  date := "2026-12-21"
  says := "\"From outside they look the same\" was built in, and the robber and the framed dissident live under the same power. Ask whether an innocent person could show it."
  outcome := .upheld
  reply := "Right, and it's the best objection so far. The whole argument now asks about the system and not the prisoner."

@[challenge] def c20 : Challenge where
  to := `Phrases.ShutOutOfWhatIsShared
  date := "2026-12-21"
  says := "It counts things, so apartheid's worse schools don't count as being shut out, and someone with no children is shut out of a playground."
  outcome := .upheld
  reply := "Right on both. It now goes by worth, and by what people are kept from. Being left the worst tenth is still open."

@[challenge] def c21 : Challenge where
  to := `Cases.killedTheOneAtTheDoor
  date := "2026-12-21"
  says := "Nothing says whether they were held rightly. A robber in a fair jail who kills the guard at the door comes out as doing no wrong."
  outcome := .upheld
  reply := "Right. Whether they were held fairly is now part of the case, and the robber is a clear case of a wrong."

@[challenge] def c22 : Challenge where
  to := `Phrases.EachOneWasNeeded
  date := "2026-12-21"
  says := "It's true of every killing when nothing would have got them free, and it ignores that another way out would have killed fewer."
  outcome := .upheld
  reply := "Right. It now has to have got them free. Killing without hope, and going the way that kills more, are both open questions."

@[challenge] def c23 : Challenge where
  to := `GettingFree.same_killings_different_need
  date := "2026-12-21"
  says := "It says the same killings get two answers, and only one of the answers is settled. It also has no room for what they had reason to fear."
  outcome := .upheld
  reply := "Right. It claims less now, and what was needed goes by what they had good reason to believe."

@[challenge] def c24 : Challenge where
  to := `Phrases.WhoTheyAreMakesNoDifference
  date := "2026-12-21"
  says := "It only checks for critics. A court that jails one race and lets the other go can't even be described."
  outcome := .upheld
  reply := "Right. It now covers anyone out of favor, for politics, race or faith. How long someone is jailed still can't be said."

@[challenge] def c25 : Challenge where
  to := `Phrases.OnlyJailsFor
  date := "2026-12-21"
  says := "No real court passes, because one honest mistake makes the whole system unfair."
  outcome := .upheld
  reply := "Right that it's an ideal, and it now says so. How many mistakes are too many is listed as a question about values."

@[challenge] def c26 : Challenge where
  to := `Prisoners.critics_under_either_can_complain
  date := "2026-12-21"
  says := "The comment says everyone under the system has a complaint, and the proof only covers two cases already in the library."
  outcome := .upheld
  reply := "Right. It now claims only that, and says what the model can't tell apart."

@[challenge] def c27 : Challenge where
  to := `Cases.goodHereditaryGovernor
  date := "2026-12-21"
  says := "The question is answered by calling the case clear. Someone who judges a government by its results would say a risk isn't yet a wrong, and the link to the kind owner is only in a comment."
  outcome := .upheld
  reply := "Right about the link. It's now proved, from a premise that can be denied: that a ruler nothing can stop can reach your own life. The case stays clear by a person's ruling, and the other view is listed as a question about values."

@[challenge] def c28 : Challenge where
  to := `Phrases.ABadRulerWouldGo
  date := "2026-12-21"
  says := "It passes a dictator who goes only if everyone objects, his own general included."
  outcome := .upheld
  reply := "Right. He now has to go when three quarters object, whoever the rest are. Three quarters is a choice, like any number."

@[challenge] def c29 : Challenge where
  to := `Cases.visitorUnderTheBadSon
  date := "2026-12-21"
  says := "Being a visitor or too young excused having no protection from a tyrant, and not only having no vote."
  outcome := .upheld
  reply := "Right. Those reasons now apply only to having no vote."

@[challenge] def c30 : Challenge where
  to := `WhoComesNext.same_power_father_and_son
  date := "2026-12-21"
  says := "The model can't say who picks the ruler or who comes next, so \"nobody chose him\" does no work."
  outcome := .upheld
  reply := "Right, and the argument no longer claims it does. It's about whether a bad ruler can be stopped. Who picks the next one is listed as something the model can't say."

@[challenge] def c31 : Challenge where
  to := `Phrases.LeftOutOfASayOthersHave
  date := "2026-12-21"
  says := "It gives every worker with no vote on who runs the company a complaint."
  outcome := .upheld
  reply := "Right. It's now said to be about countries and towns, and which organizations it covers is listed as a question."

@[challenge] def c32 : Challenge where
  to := `Governing.CouncilOfAnySize
  date := "2026-12-21"
  says := "It says size doesn't fix a council, but by the library's own test a council of three out of five is safe. What size doesn't fix is being left out."
  outcome := .upheld
  reply := "Right. The two are now separate steps: a bigger council is safer, and still gives no say to whoever is left off it."

@[challenge] def c33 : Challenge where
  to := `Governing.AlwaysOutvoted
  date := "2026-12-21"
  says := "It says a vote has the same problem as a council, and then finds that outvoted people have no complaint. Two people whom the other three always outvote were counted as having a say."
  outcome := .upheld
  reply := "Right. That's now a case of its own, and it's open."

@[challenge] def c34 : Challenge where
  to := `Cases.electedCouncil
  date := "2026-12-21"
  says := "An elected parliament is judged the same as a council that picked itself, so every voter outside parliament has a complaint."
  outcome := .upheld
  reply := "Right, and it was the worst mistake here. The model now says who can replace the council."

@[challenge] def c35 : Challenge where
  to := `Phrases.ABadRulerWouldGo
  date := "2026-12-21"
  says := "It fails almost every real parliament and court, and a king with no power."
  outcome := .upheld
  reply := "Right about parliaments: being able to replace the council now counts. The ruler is now said to be whoever has the power, so a king without any isn't one."

@[challenge] def c36 : Challenge where
  to := `WhoKeepsTheSafeguard.record
  date := "2026-12-21"
  says := "A step said no safeguard that asks people is safe from all of them. The theorem only showed that some pattern of objections leaves the ruler in, which may be nobody objecting at all."
  outcome := .upheld
  reply := "Right. The step and its theorem are gone."

@[challenge] def told1 : Challenge where
  to := `Believing.record
  date := "2026-12-21"
  says := "It said that if nobody can interfere with what someone says, their word is a reason. That's false for a free person who'd say they're content either way, and an owner who wants the truth told leaves the slave's word a reason."
  outcome := .upheld
  reply := "Right, and it was the worst mistake here. What each person wants said is now in the model. Being free to speak is neither enough nor needed: what counts is whether the words depend on the truth."

@[challenge] def told2 : Challenge where
  to := `Believing.record
  date := "2026-12-21"
  says := "It said a copy adds nothing even when you've no way to know it's a copy, which quietly settles a question the library leaves open."
  outcome := .upheld
  reply := "Right. The result now covers only people you're right about, and the hidden copy is an open case."

@[challenge] def told3 : Challenge where
  to := `Believing.record
  date := "2026-12-21"
  says := "It had nowhere to put people who disagreed. Ten who say so out of thirty looked the same as ten out of ten."
  outcome := .upheld
  reply := "Right. You can now hear a denial, and hear that someone said nothing, and one witness against two is a clear case."

@[challenge] def told4 : Challenge where
  to := `Phrases.MightNotHaveHeardIt
  date := "2026-12-21"
  says := "It was called 'independent', but two suspects who agreed on a story pass it."
  outcome := .upheld
  reply := "Right. It's now called news, and independence is a phrase of its own: nothing links them but the truth."

@[challenge] def told5 : Challenge where
  to := `Cases.nineRepeatIt
  date := "2026-12-21"
  says := "People who only heard it from the witness still choose what to pass on, and that choice can tell you something."
  outcome := .upheld
  reply := "Right. The nine are now people who'd repeat it true or not, and a careful repeater is a clear case that does add something."

@[challenge] def c37 : Challenge where
  to := `CanTheVoteBeEnded.no_lawful_way_is_left
  date := "2026-12-21"
  says := "It said that once voting is ended it doesn't matter if everyone changes their mind. That's true only by how \"ended\" was defined, and people have brought down rulers after the vote was gone."
  outcome := .upheld
  reply := "Right. It now says only that no lawful way is left, says that this follows from the definition, and points to the argument about getting free by force."

@[challenge] def c38 : Challenge where
  to := `Cases.mostCouldEndTheVote
  date := "2026-12-21"
  says := "It's called a clear wrong that a bare majority could change how people vote, but that's the law in some steady democracies."
  outcome := .upheld
  reply := "Right. It's an open question now, and the claim that depended on it is gone."

@[challenge] def c39 : Challenge where
  to := `Phrases.TheVoteWouldSurvive
  date := "2026-12-21"
  says := "\"A third of the people can stop it\" isn't what a two-thirds rule gives, since real ones count seats. And the choice of a third wasn't listed as a choice."
  outcome := .upheld
  reply := "Right. How few people can save the vote is now an open question, and there's a step showing that seats and people come apart. Real rules based on districts still mostly fail this test, which may be too strict."

@[challenge] def c40 : Challenge where
  to := `CanTheVoteBeEnded.voting_against_isnt_resisting
  date := "2026-12-21"
  says := "It took everyone who voted against the leader to be someone who'd resist ending the vote. In Germany in 1933 some who had run against Hitler voted for the law that ended it."
  outcome := .upheld
  reply := "Right. The two are now separate, and this theorem shows the gap."

@[challenge] def c41 : Challenge where
  to := `Phrases.CouldEverTipIt
  date := "2026-12-21"
  says := "It says of a sworn backer that their objection could tip it, and \"only there can the others ever win\" ignores new voters and people who die or move."
  outcome := .upheld
  reply := "Right on both. The complaint is now only for people who aren't sworn backers, the claim is narrower, and a changing country is listed as something the model can't say."

@[challenge] def opinion1 : Challenge where
  to := `Believing.SecondOpinion.record
  date := "2026-12-21"
  says := "It says the fact to find out is how often the two are wrong together. Two radiologists who miss the same tumors are wrong together as often as the two students, and the second counts for more, not less."
  outcome := .upheld
  reply := "Right, and it changes the lesson for AI. What counts is how often they raise the same false alarms. Shared misses don't count against a yes. The radiologists are now a clear case."

@[challenge] def opinion2 : Challenge where
  to := `Believing.SecondOpinion.record
  date := "2026-12-21"
  says := "'Doubles' isn't what it refutes. It refutes 'counts in full', and an independent witness who's right nine times in ten takes 2 to 1 to 18 to 1."
  outcome := .upheld
  reply := "Right. The claim is now 'worth as much as the first would be alone'."

@[challenge] def opinion3 : Challenge where
  to := `Cases.secondWitness
  date := "2026-12-21"
  says := "Seeing it for yourself doesn't make two witnesses independent. Two people can look through the same fog."
  outcome := .upheld
  reply := "Right. The case now says nothing that would mislead one would mislead the other, and the theorem says that's built in."

@[challenge] def opinion4 : Challenge where
  to := `Believing.SecondOpinion.wrong_together_counts_once
  date := "2026-12-21"
  says := "It covers only exact copies you know to be copies, and a record of past cases is only a sample."
  outcome := .upheld
  reply := "Right. It now says so, and tying a measured rate to a weight is listed as the next step."

@[challenge] def opinion5 : Challenge where
  to := `Believing.SecondOpinion.matching_stories_count_against
  date := "2026-12-21"
  says := "The model has no story details, only yes and no, and it didn't prove that each suspect alone counts for something."
  outcome := .upheld
  reply := "Right. The case now says what it models, and the theorem proves each counts alone."

@[challenge] def five1 : Challenge where
  to := `Evidence.NeverUnlessTheFirstDoesAddsNothing
  date := "2026-12-23"
  says := "This was called 'only repeats', and it also covers a friend who reads the scan perfectly and speaks up only to confirm. So the clash refuted a claim nobody makes."
  outcome := .upheld
  reply := "Right, and it was the worst mistake here. A mere repeater is now someone whose answer depends only on what the first person said, and it's proved that they add nothing. The friend who chooses doctors is described as knowing something you don't."

@[challenge] def five2 : Challenge where
  to := `Believing.FiveAgree.five_can_be_worth_less_than_two
  date := "2026-12-23"
  says := "It said the other three can only be wrong when those two are. Each of them is also wrong alone."
  outcome := .upheld
  reply := "Right, it was backwards. Whenever the two are both wrong about bad work, so are the other three."

@[challenge] def five3 : Challenge where
  to := `Believing.FiveAgree.record
  date := "2026-12-23"
  says := "'14 to 1 is the least it could be' had no proof, and it's only true if the pairs are wrong together 3 times in 60 on good work as well as bad. If that holds only for bad work, it's 10 to 1."
  outcome := .upheld
  reply := "Right. The condition is now stated, and the least is proved for any five who meet it."

@[challenge] def five4 : Challenge where
  to := `Believing.FiveAgree.record
  date := "2026-12-23"
  says := "Even odds beforehand are built in and never said. If one piece of work in ten is good, 14 to 1 leaves it about 61% likely."
  outcome := .upheld
  reply := "Right. The first step and an ending now say so."

@[challenge] def five5 : Challenge where
  to := `Believing.FiveAgree.record
  date := "2026-12-23"
  says := "It said that counting how often all five are wrong together answers the question. How often all five pass good work matters too. And with work of varying difficulty five are better than two."
  outcome := .upheld
  reply := "Right. It now asks for both counts, and the opponent's reply gives the ordinary case."

@[challenge] def strength1 : Challenge where
  to := `Cases.matchingPlate
  date := "2026-12-23"
  says := "The numbers contradict the story. A witness who's right half the time can't also name each of 25 wrong plates one time in ten. With numbers that fit, the teenager can move you exactly as far as alone."
  outcome := .upheld
  reply := "Right. There are now 17 plates and the wrong answers are spread over the other 16, with a teenager who's honest one time in five."

@[challenge] def strength2 : Challenge where
  to := `Believing.StrengthOrMovement.record
  date := "2026-12-23"
  says := "The reasons for how far you move were only prose, and one was wrong: after the first blood test you weren't nearly sure. What matters is whether the first voice left you below even."
  outcome := .upheld
  reply := "Right, and it's the better result. That rule is now proved in general, and the same laboratories are tried on a common condition and a rare one."

@[challenge] def strength3 : Challenge where
  to := `Believing.StrengthOrMovement.record
  date := "2026-12-23"
  says := "The best reply, that the match shows the teenager was honest, wasn't answered, and the file said the model couldn't cover it."
  outcome := .upheld
  reply := "Right on both. It's now a step: the match does show honesty and doesn't add strength. The opponent's reply is now the one that wins, where something else links the witnesses."

@[challenge] def strength4 : Challenge where
  to := `Evidence.SameTeacherWorthMentioning
  date := "2026-12-23"
  says := "The clear cases don't put the line between 1.1 and 3.2. They allow 1.06 to 3.99. The other ends were borrowed or chosen."
  outcome := .upheld
  reply := "Right. The range is now what the cases allow, and whether to go by strength at all is listed as a question."

@[challenge] def strength5 : Challenge where
  to := `Phrases.AddsItsFullWeight
  date := "2026-12-23"
  says := "It's true of a copy once you're already certain, because nothing can add anything then. And someone who denies it was said to move you less when they moved you more."
  outcome := .upheld
  reply := "Right on both. Full weight now needs you to be in doubt, and movement counts in either direction."

end Challenges
