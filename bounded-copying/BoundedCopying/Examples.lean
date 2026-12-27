import BoundedCopying.FatherDisplays

/-! Boundary cases for the expansion relation. All indices start at zero. -/
namespace OrdinalAnalysis.Father.MainDisplay
set_option autoImplicit false

-- Empty is terminal. At 0 and 1 there is only a single outgoing label.
example : raw 2 [] 0 = none := by decide
example : raw 2 [2, 0] 0 = some [2] := by decide
example : raw 2 [0, 1] 0 = some [0] := by decide
example : raw 2 [0, 1] 1 = none := by decide

-- The second last 1 starts the block [1, 1].
example : raw 2 [1, 2, 1, 1, 2] 0 = some [1, 2] := by decide
example : raw 2 [1, 2, 1, 1, 2] 1 = some [1, 2, 1, 1] := by decide
example : raw 2 [1, 2, 1, 1, 2] 2 = some [1, 2, 1, 1, 1, 1] := by decide

-- Too few exact matches, then no exact match, then no smaller letter.
example : raw 3 [1, 3, 1, 2] 2 = some [1, 3, 1, 1, 3, 1] := by decide
example : raw 2 [1, 2, 1, 5, 4] 2 = some [1, 2, 1, 5, 1, 5] := by decide
example : raw 2 [3, 5, 2] 2 = some [3, 5] := by decide

-- The external top is distinct from the terminal empty word.
example : All 2 (some []) none := ⟨0, rfl⟩
example : All 2 (some [1, 2, 3]) none := ⟨3, rfl⟩

end OrdinalAnalysis.Father.MainDisplay
