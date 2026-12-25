import Lean

/-! What gets written down about each argument, so a person can read it and a program can check it.

A record names the results and areas it's about. `#check_library` fails if a name doesn't exist. -/

/-- One subject, with its own small world. -/
structure Area where
  title : String
  question : String
  /-- Where its shared files live, such as `Arguments.Areas.Power`. -/
  folder : Lean.Name
  /-- The world claims in this area are about, if it has one. -/
  world : Option Lean.Name := none
  /-- The worlds where every accepted claim holds: one for each setting of the open questions. -/
  worlds : Option Lean.Name := none

structure Source where
  author : String
  title : String
  date : String := ""
  url : String := ""

/-- What a step showed. -/
inductive Verdict where
  /-- It follows. -/
  | follows
  /-- It doesn't, and here's the case. -/
  | fails
  /-- One word was hiding two ideas. -/
  | splits
  /-- It broke something the library already held. Needs an entry in `Corrections.lean`. -/
  | breaks
  /-- It could go either way. -/
  | undecided
  deriving Repr

structure Step where
  verdict : Verdict
  /-- The theorem behind it. -/
  by_ : Lean.Name
  /-- In plain English. Left out, the theorem's own description is used. -/
  says : String := ""

/-- Where the digging stopped. -/
inductive Ending where
  /-- Settled by proof. -/
  | proved (says : String)
  /-- A question about the world: go and check. -/
  | fact (says : String)
  /-- What matters more. No fact settles it. -/
  | value (says : String)
  /-- What a word should cover. -/
  | meaning (says : String)
  /-- The model can't say it yet. -/
  | model (says : String)

inductive Outcome where
  /-- The challenger was right, and it's been changed. -/
  | upheld
  | rejected
  /-- Waiting for a person. -/
  | undecided
  deriving BEq

/-- An objection to anything in the library: an argument, phrase, case, claim or result. They're kept in
`Arguments/Challenges.lean`, so a program can add one without editing the argument. -/
structure Challenge where
  to : Lean.Name
  date : String
  says : String
  outcome : Outcome := .undecided
  reply : String := ""

/-- How far it's been taken. -/
inductive Stage where
  /-- Written down, not dug into. -/
  | sketched
  /-- Definitions tested on cases, the opponent heard, every line followed to an ending. -/
  | dug
  /-- Attacked by a fresh reader who saw only the source and the translation. -/
  | challenged
  deriving BEq

structure Argument where
  title : String
  /-- The area it's in. -/
  area : Lean.Name
  /-- The argument it digs further into. -/
  partOf : Option Lean.Name := none
  source : Option Source := none
  question : String
  says : String
  steps : List Step
  /-- The best reply to it. -/
  opponent : String := ""
  endings : List Ending := []
  /-- Shared phrases, cases and claims this argument brought in that now live in `Areas/`. -/
  adds : List Lean.Name := []
  stage : Stage := .sketched

/-- Something the library held and had to change. -/
structure Correction where
  date : String
  was : String
  now : String
  brokenBy : Lean.Name
  /-- The result that showed it. -/
  by_ : Lean.Name

/-- Answers for a table row, vouched for by a theorem that they match the phrase: the checker sees the
theorem's statement, so it sees the phrase. -/
def matching {P : Prop} (_ : P) (answers : List (Option Bool)) : List (Option Bool) := answers

/-- Does each phrase hold in each case? `none` where nobody has worked it out. -/
structure Table where
  cases : List Lean.Name
  rows : List (Lean.Name × List (Option Bool))
