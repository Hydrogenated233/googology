import BoundedCopying.FatherWellFounded

/-!
A second description of the root by the ordered list of positions.
The two descriptions agree for every positive order. Shifting all
letters by one intertwines the two displays, index by index.
-/
namespace OrdinalAnalysis.Father
set_option autoImplicit false

/-- All occurrences of z, numbered from the left starting at zero. -/
def positions (z : Nat) : Seq → List Nat
  | [] => []
  | x :: t =>
    let rest := (positions z t).map Nat.succ
    if x = z then 0 :: rest else rest

theorem positions_length (z : Nat) (p : Seq) : (positions z p).length = p.count z := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    by_cases e : v = z <;> simp [positions, e, ih]

/-- Truncated subtraction selects the first occurrence if there are too few. -/
theorem locate_position {d z : Nat} (pos : 0 < d) (p : Seq) (has : z ∈ p) :
    (positions z p)[(positions z p).length - d]? = some (locate d z p) := by
  rw [positions_length]
  induction p with
  | nil => contradiction
  | cons v p ih =>
    by_cases e : v = z
    · subst v
      by_cases few : p.count z < d
      · simp [positions, locate, few, show p.count z + 1 - d = 0 by omega]
      have hit : z ∈ p := List.count_pos_iff.mp (by omega)
      have eq : p.count z + 1 - d = p.count z - d + 1 := by omega
      simp [positions, locate, few, eq, ih hit]
    have hit : z ∈ p := by simpa [Ne.symm e] using has
    simp [positions, locate, e, ih hit]

/-- The order of the tests matters. Only an empty list triggers the fallback. -/
def byPositions (d z : Nat) (p : Seq) : Nat :=
  let hits := positions z p
  match hits[hits.length - d]? with
  | some i => i
  | none => if p.any (· ≤ z) then fallback z p else p.length

theorem start_byPositions {d : Nat} (pos : 0 < d) (z : Nat) (p : Seq) :
    start d z p = byPositions d z p := by
  by_cases h : z ∈ p
  · simp [start, byPositions, h, locate_position pos p h]
  have nil : positions z p = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [positions_length, List.count_eq_zero_of_not_mem h]
  simp [start, byPositions, h, nil]

/-- Every letter to the right of the fallback is too large to be a root. -/
theorem fallback_rightmost (z : Nat) (p : Seq) (has : p.any (· ≤ z)) :
    ∀ y ∈ p.drop (fallback z p + 1), z < y := by
  induction p using reverseInduction with
  | nil => simp at has
  | append_singleton p x ih =>
    by_cases h : x ≤ z
    · have eq : fallback z (p ++ [x]) = p.length := by simp [fallback, List.findIdx_cons, h]
      simp [eq]
    have eq : fallback z (p ++ [x]) = fallback z p := by simp [fallback, List.findIdx_cons, h]
    have prev : p.any (· ≤ z) := by simpa [h] using has
    have l : fallback z p + 1 ≤ p.length := by
      have pos : 0 < p.length := by
        cases p with
        | nil => simp at prev
        | cons => simp
      unfold fallback
      omega
    rw [eq, List.drop_append_of_le_length l]
    intro y e
    rcases List.mem_append.mp e with a | b
    · exact ih prev y a
    have : y = x := List.mem_singleton.mp b
    omega

namespace MainDisplay

theorem locate_shift (d z : Nat) (p : Seq) :
    locate d (z + 1) (p.map Nat.succ) = locate d z p := by
  have counts (q : Seq) : (q.map Nat.succ).count (z + 1) = q.count z := by
    induction q with
    | nil => rfl
    | cons y q ih => simp [List.count_cons, ih]
  induction p with
  | nil => rfl
  | cons v p ih => simp [locate, counts, ih]

theorem start_shift (d z : Nat) (p : Seq) :
    start d (z + 1) (p.map Nat.succ) = start d z p := by
  have f : (fun x => decide (x ≤ z + 1)) ∘ Nat.succ = fun x => decide (x ≤ z) := by
    funext x
    simp
  simp [start, locate_shift, List.mem_map, List.any_map, f, fallback,
    ←List.map_reverse, List.findIdx_map]

theorem copies_shift (b : Seq) (k : Nat) :
    copies (b.map Nat.succ) k = (copies b k).map Nat.succ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [copies_succ, ih]

theorem raw_shift (d : Nat) (s : Seq) (k : Nat) :
    raw d (s.map Nat.succ) k = (step d s k).map (List.map Nat.succ) := by
  cases s using reverseInduction with
  | nil => rfl
  | append_singleton p x =>
    cases x with
    | zero =>
      by_cases e : k = 0 <;> simp [raw, step, e, List.dropLast_append_of_ne_nil]
    | succ x =>
      simp [raw, step, List.dropLast_append_of_ne_nil, start_shift, List.map_take]
      rw [←List.map_drop, copies_shift]

end MainDisplay
end OrdinalAnalysis.Father
