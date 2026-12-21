import Arguments.Core.Tools
import Arguments.Core.Record

/-! What the library held and had to change, and the argument that showed it. Nothing is deleted: the
old version stays where it was, marked with what broke it. -/

namespace Corrections

@[correction] def anyPower : Correction where
  date := "2026-12-21"
  was := "Any power over you that nobody can stop is a wrong, whether or not it's used."
  now := "It's a wrong when it could cost you more than you should have to bear."
  brokenBy := `Watching.record
  by_ := `Watching.any_power_makes_friends_tyrants

@[correction] def rebuiltFree : Correction where
  date := "2026-12-21"
  was := "You're free if you get your way in your own affairs, it would take several people to change that, and nobody can steer you."
  now := "That misses what stopping you would cost, so it counts a friend's frown as a loss of freedom. The definition hasn't been repaired yet."
  brokenBy := `Watching.record
  by_ := `Watching.rebuilt_definition_fails_too

@[correction] def complaint : Correction where
  date := "2026-12-21"
  was := "One word, \"complaint\", covered everything a person might object to."
  now := "It was two ideas: a complaint about power over you, and one about being treated as less than equal. The second now has its own area."
  brokenBy := `Schools.record
  by_ := `Schools.nor_is_a_vote_for_separate_schools

@[correction] def sizeGuards : Correction where
  date := "2026-12-21"
  was := "The more people there are, the harder it is to override you."
  now := "Only if power is spread among them. One person stronger than all the rest is enough at any size."
  brokenBy := `Ideas.Keeping.record
  by_ := `Ideas.Keeping.size_without_spread

@[correction] def loneMinority : Correction where
  date := "2026-12-21"
  was := "Having many groups never protects a lone minority that bears the whole cost."
  now := "It depends on bystanders. If groups a measure doesn't touch let it through, there's no protection. If they vote no, there is."
  brokenBy := `Logrolling.record
  by_ := `Phrases.bystanders_decide_persecution

@[correction] def brutusFourth : Correction where
  date := "2026-12-21"
  was := "Brutus's fourth reason needs the claim that unchecked power will be abused."
  now := "It needs only that nobody should be left open to abuse."
  brokenBy := `MadisonAndBrutus.record
  by_ := `MadisonAndBrutus.brutus_needs_less

@[correction] def workable : Correction where
  date := "2026-12-20"
  was := "Madison's conclusion holds whether or not a large republic can work."
  now := "That comes from reading him as all or nothing. On the words he wrote, it depends on a large republic being workable."
  brokenBy := `Federalist10.LargeRepublic.record
  by_ := `Federalist10.LargeRepublic.asWritten_needs_workable

@[correction] def isntEnough : Correction where
  date := "2026-12-21"
  was := "Spending \"isn't enough\" if it falls short from some starting point."
  now := "That's true of any spending. It has to fall short from where you actually start."
  brokenBy := `Schools.record
  by_ := `Phrases.falling_short_somewhere_is_empty

@[correction] def fewestVotes : Correction where
  date := "2026-12-21"
  was := "You have an equal say if only the number of votes counts and yours can decide."
  now := "Voting for something must never hurt it, too. Otherwise a vote where the fewest win would count."
  brokenBy := `Ideas.Free.record
  by_ := `Ideas.Free.fewest_win_isnt_a_say

@[correction] def twoIsTooFew : Correction where
  date := "2026-12-21"
  was := "If it takes at least two people to overrule you, you may count as free."
  now := "Two is too few. A slave whose two kind owners must agree is still a slave."
  brokenBy := `Ideas.Free.record
  by_ := `Ideas.Free.guarded_frees_two_owners_slave

@[correction] def objectionEnough : Correction where
  date := "2026-12-21"
  was := "You're governed and not owned if your own objection is enough to stop anyone taking over your life."
  now := "That would make a jailed robber a slave. A fair legal system can take it over."
  brokenBy := `Answering.record
  by_ := `Governing.jail_isnt_slavery

@[correction] def tookFirst : Correction where
  date := "2026-12-21"
  was := "Someone may be jailed if they took from others first, under a rule that binds everyone."
  now := "It depends on the system and not the prisoner: whether it would let an innocent critic go, and treat a guilty one like anyone else."
  brokenBy := `Prisoners.record
  by_ := `Prisoners.guilty_and_singled_out

@[correction] def neededToGetFree : Correction where
  date := "2026-12-21"
  was := "A killing was needed if sparing that person would have left them still held."
  now := "It also has to have got them free. Otherwise every killing is needed when nothing would work."
  brokenBy := `GettingFree.record
  by_ := `GettingFree.sparing_someone_isnt_enough

@[correction] def removableOnPaper : Correction where
  date := "2026-12-21"
  was := "People are safe from a bad ruler if that ruler would go when everyone objects."
  now := "The ruler has to go when three quarters object, whoever the rest are. Otherwise one friend is enough to keep them in."
  brokenBy := `WhoComesNext.record
  by_ := `WhoComesNext.removable_on_paper

@[correction] def theCouncilIsNeverWrong : Correction where
  date := "2026-12-21"
  was := "A council that removes every bad ruler keeps people safe, so whether they're wronged by having no say is open."
  now := "Somebody has to decide a ruler is bad, and they can side with that ruler. People protected only by a council have a complaint, whatever its size."
  brokenBy := `WhoKeepsTheSafeguard.record
  by_ := `WhoKeepsTheSafeguard.half_the_council_keeps_them

@[correction] def everyCouncilIsTheSame : Correction where
  date := "2026-12-21"
  was := "Anyone who isn't on the council that can remove a ruler has no say in who rules."
  now := "They have one if they can vote the council out."
  brokenBy := `WhoKeepsTheSafeguard.record
  by_ := `WhoKeepsTheSafeguard.an_elected_council_is_different

end Corrections
