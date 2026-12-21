import Arguments.Core.Record
import Arguments.Core.Tools

/-! The subjects the library is divided into. -/

namespace Areas

@[area] def power : Area where
  title := "Power over others"
  question := "When is someone's power over you something to object to?"
  folder := `Arguments.Areas.Power
  world := some `Power.World
  worlds := some `Power.worlds

@[area] def standing : Area where
  title := "Being treated as an equal"
  question := "When can you object to what a decision treats you as?"
  folder := `Arguments.Areas.Standing
  world := some `Standing.World
  worlds := some `Standing.worlds

@[area] def governing : Area where
  title := "Being ruled"
  question := "Do the people who can overrule you have to answer to you?"
  folder := `Arguments.Areas.Governing

@[area] def voting : Area where
  title := "Votes and majorities"
  question := "What does putting something to a vote settle, and what does it hide?"
  folder := `Arguments.Areas.Voting

@[area] def evidence : Area where
  title := "Evidence"
  question := "What do the facts you're given actually show, and when is someone's word a reason to believe it?"
  folder := `Arguments.Areas.Evidence

@[area] def government : Area where
  title := "Forms of government"
  question := "What kind of government is acceptable, and how large can it be?"
  folder := `Arguments.Areas.Government

end Areas
