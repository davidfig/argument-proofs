import Arguments.Core.Tools

/-! Shared phrases about what facts show. -/

namespace Phrases

/-- How something comes out: where it starts, plus what's spent on it times what each bit adds. -/
def outcome (start effect spent : Int) : Int := start + effect * spent

/-- Starting from here, spending this much still falls short. (It used to say "somewhere it falls short",
which is true of any spending at all: `falling_short_somewhere_is_empty`.) -/
@[phrase "doesn't work"]
def IsntEnough (start effect spent target : Int) : Prop := outcome start effect spent < target

/-- Spending more adds nothing, or makes it worse. -/
@[phrase "doesn't work"]
def DoesntHelp (effect : Int) : Prop := effect ≤ 0

/-- They come apart: something can help and still not be enough. -/
theorem helps_but_isnt_enough : ∃ start effect spent target, IsntEnough start effect spent target ∧ ¬ DoesntHelp effect :=
  ⟨0, 1, 1, 10, by unfold IsntEnough; decide, by unfold DoesntHelp; decide⟩

/-- Whatever you spend and however much it helps, some starting point is too low. So "it falls short
somewhere" says nothing about the spending. -/
theorem falling_short_somewhere_is_empty (effect spent target : Int) :
    ∃ start, IsntEnough start effect spent target :=
  ⟨target - effect * spent - 1, by unfold IsntEnough outcome; omega⟩

end Phrases
