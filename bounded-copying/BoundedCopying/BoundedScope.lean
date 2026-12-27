import BoundedCopying.BoundedWellFounded

/-!
The bound can depend on both letters, with no prescribed alphabet.
If a fresh bound can be chosen at every step, even one allowed
initial letter suffices for an infinite descent.
-/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {s t b r : Word} {n x : Nat}

theorem no_new_letter (ne : b ≠ []) (per : r <+: b ++ r) : r ⊆ b := by
  have pos : 0 < b.length := List.length_pos_iff.mpr ne
  have inside (i : Nat) (hi : i < r.length) : r[i] ∈ b := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rw [per.getElem hi]
      by_cases h : i < b.length
      · rw [List.getElem_append_left h]
        exact List.getElem_mem _
      rw [List.getElem_append_right (by omega)]
      exact ih (i - b.length) (by omega) (by omega)
  intro y mem
  obtain ⟨i, l, e⟩ := List.getElem_of_mem mem
  exact e ▸ inside i l

/-- A move may use any initial letter. The same function governs every step. -/
inductive LocalMove (cap : Nat → Nat → Nat) : Word → Word → Prop where
  | cut {p q : Word} {x : Nat} : p <+: q → LocalMove cap p (q ++ [x])
  | small {p : Word} {x y : Nat} : y < x → LocalMove cap (p ++ [y]) (p ++ [x])
  | grow {p b r : Word} {z x : Nat} :
      z < x → b.head? = some z → b.count z ≤ cap z x → r <+: b ++ r →
      LocalMove cap (p ++ b ++ r) (p ++ b ++ [x])

theorem local_bound (cap : Nat → Nat → Nat) (n : Nat) :
    ∃ d, ∀ z ∈ List.range n, ∀ x ∈ List.range n, cap z x ≤ d := by
  have hz (z : Nat) : ∃ D, ∀ d ≥ D, ∀ x ∈ List.range n, cap z x ≤ d :=
    finite_union (List.range n) (fun x d => cap z x ≤ d)
      (fun x _ => ⟨cap z x, fun _ h => h⟩)
  obtain ⟨D, h⟩ := finite_union (List.range n)
    (fun z d => ∀ x ∈ List.range n, cap z x ≤ d) (fun z _ => hz z)
  exact ⟨D, h D (Nat.le_refl _)⟩

theorem local_step {cap : Nat → Nat → Nat} {d : Nat}
    (bound : ∀ z ∈ List.range n, ∀ x ∈ List.range n, cap z x ≤ d)
    (h : s ⊆ List.range n) (e : LocalMove cap t s) :
    Move d (List.range n) t s ∧ t ⊆ List.range n := by
  cases e with
  | cut v =>
    refine ⟨.cut v, fun _ m => h (List.mem_append.mpr (.inl ?_))⟩
    exact v.subset m
  | @small p x y l =>
    have u := List.mem_range.mp (h (by simp : x ∈ p ++ [x]))
    refine ⟨.small l, ?_⟩
    intro a mem
    simp at mem
    rcases mem with m | rfl
    · exact h (by simp [m])
    exact List.mem_range.mpr (Nat.lt_trans l u)
  | @grow p b r z x l head count per =>
    have zmem := h (by simp [List.mem_of_mem_head? head] : z ∈ p ++ b ++ [x])
    have xmem := h (by simp : x ∈ p ++ b ++ [x])
    have ne : b ≠ [] := by rintro rfl; contradiction
    refine ⟨.grow ⟨z, zmem, l, head, Nat.le_trans count (bound z zmem x xmem), per⟩, ?_⟩
    intro a mem
    apply h
    apply List.mem_append.mpr
    left
    exact (List.mem_append.mp mem).elim id
      (fun m => List.mem_append.mpr (.inr (no_new_letter ne per m)))

/-- Each pair of letters can have its own fixed cap, with no global maximum. -/
theorem local_wellFounded (cap : Nat → Nat → Nat) : WellFounded (LocalMove cap) := by
  constructor
  intro s
  obtain ⟨n, h⟩ := finite_union s (fun x m => x < m)
    (fun x _ => ⟨x + 1, fun _ k => k⟩)
  obtain ⟨d, bound⟩ := local_bound cap n
  suffices ∀ t, t ⊆ List.range n → Good d (List.range n) t → Acc (LocalMove cap) t from
    this s (fun _ mem => List.mem_range.mpr (h n (Nat.le_refl _) _ mem))
      ((wellFounded d _).apply s)
  intro t sub acc
  induction acc with
  | intro a _ ih =>
    constructor
    intro y e
    obtain ⟨v, k⟩ := local_step bound sub e
    exact ih y v k

/-- Dropping the uniform occurrence bound, still using the sole start 0. -/
def Free (t s : Word) := ∃ d, Move d [0] t s

def exampleWord (n : Nat) : Word := [0, 1] ++ List.replicate n 0 ++ [1]

theorem example_step (n : Nat) : Free (exampleWord (n + 1)) (exampleWord n) := by
  let b := [0, 1] ++ List.replicate n 0
  have eq : exampleWord (n + 1) = [] ++ b ++ [0, 1] := by
    simp [exampleWord, b, List.replicate_succ', List.append_assoc]
  rw [eq]
  exact ⟨b.count 0, .grow (p := []) (b := b) (r := [0, 1]) (x := 1)
    ⟨0, by simp, by decide, rfl, (Nat.le_refl _), ⟨List.replicate n 0 ++ [0, 1], rfl⟩⟩⟩

theorem free_not_wellFounded : ¬ WellFounded Free := by
  have impossible (s : Word) (a : Acc Free s) : ∀ n, s ≠ exampleWord n := by
    induction a with
    | intro s _ ih =>
      rintro n rfl
      exact ih _ (example_step n) (n + 1) rfl
  exact fun h => impossible _ (h.apply (exampleWord 0)) 0 rfl

end OrdinalAnalysis.Bounded
