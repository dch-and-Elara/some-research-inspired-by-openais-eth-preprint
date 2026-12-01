import RawReadTwoGraph

namespace WidthPaper.ReadTwo

abbrev Slots (α : Type) := α → Option (Fin 3)

abbrev Clause (n : Nat) := List (Literal n)

/-- An event carries the variable identity alongside its physical slot. -/
inductive RawEvent (n : Nat)
  | introduce (v : Fin n) (j : Fin 3)
  | clause (c : Clause n)
  | forget (v : Fin n) (j : Fin 3)

end WidthPaper.ReadTwo
