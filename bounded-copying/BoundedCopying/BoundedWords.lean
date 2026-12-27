import BoundedCopying.Natural

/-! Basic combinatorics of finite and infinite words. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
abbrev Word := List Nat
abbrev Stream := Nat → Nat
variable {a b c i j k n x y z d : Nat} {u : Stream} {A p q r s t : Word}

def part (u : Stream) (a b : Nat) : Word :=
  List.ofFn (fun i : Fin (b - a) => u (a + i.val))

@[simp] theorem size (u : Stream) (a b : Nat) : (part u a b).length = b - a := by
  simp [part]

@[simp] theorem element (u : Stream) (a b i : Nat) (h : i < (part u a b).length) :
    (part u a b)[i] = u (a + i) := by simp [part]

@[simp] theorem no_part (u : Stream) (i : Nat) : part u i i = [] := by simp [part]

theorem join (u : Stream) (l : a ≤ b) (h : b ≤ c) :
    part u a c = part u a b ++ part u b c := by
  apply List.ext_getElem
  · simp; omega
  intro i li ri
  by_cases e : i < (part u a b).length
  · rw [List.getElem_append_left e, element, element]
  rw [List.getElem_append_right (by omega), element, element]
  simp at *
  congr 1
  omega

@[simp] theorem one (u : Stream) (i : Nat) : part u i (i + 1) = [u i] := by
  apply List.ext_getElem
  · simp
  intro j _ h
  simp at h
  obtain rfl : j = 0 := by omega
  simp

theorem end_part (u : Stream) (l : a ≤ b) : part u a (b + 1) = part u a b ++ [u b] := by
  rw [join u l (Nat.le_succ b), one]

theorem front (u : Stream) (l : a < b) : part u a b = u a :: part u (a + 1) b := by
  rw [join u (Nat.le_succ a) l, one]
  rfl

theorem window (u : Stream) (x : Nat) {e f : Nat} (l : e ≤ a) (h : a ≤ b) (r : b ≤ f) :
    (part u a b).count x ≤ (part u e f).count x := by
  rw [join u l (Nat.le_trans h r), join u h r, List.count_append, List.count_append]
  omega

theorem seen (u : Stream) (l : a ≤ i) (h : i < b) : u i ∈ part u a b := by
  rw [join u l (Nat.le_of_lt h), front u h]
  simp

theorem seen_at {x : Nat} (h : x ∈ part u a b) : ∃ i, a ≤ i ∧ i < b ∧ u i = x := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  rw [element] at e
  simp at hi
  exact ⟨a + i, by omega, by omega, e⟩

theorem finite_union (A : Word) (P : Nat → Nat → Prop)
    (h : ∀ x ∈ A, ∃ N, ∀ n ≥ N, P x n) : ∃ N, ∀ n ≥ N, ∀ x ∈ A, P x n := by
  induction A with
  | nil => simp
  | cons x A ih =>
    obtain ⟨m, hm⟩ := h x (by simp)
    obtain ⟨k, hk⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨m + k, fun n hn y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hm n (by omega)
    exact hk n (by omega) y hy

def Often (P : Nat → Prop) : Prop := ∀ N, ∃ i ≥ N, P i

theorem bounded {P : Nat → Prop} (v : ¬ Often P) : ∃ N, ∀ i ≥ N, ¬ P i := by
  simp [Often] at v
  exact v

theorem often_in (A : Word) (P : Nat → Nat → Prop)
    (h : Often (fun n => ∃ x ∈ A, P x n)) : ∃ x ∈ A, Often (P x) := by
  classical
  apply Classical.byContradiction
  intro bad
  have f (x : Nat) (hx : x ∈ A) := bounded (P := P x) (fun g => bad ⟨x, hx, g⟩)
  obtain ⟨m, hm⟩ := finite_union A (fun x n => ¬ P x n) f
  obtain ⟨i, hi, x, hx, p⟩ := h m
  exact hm i hi x hx p

theorem numerous (e : Often (fun k => u k = x)) (a d : Nat) :
    ∃ b ≥ a, d < (part u a b).count x := by
  induction d with
  | zero =>
    obtain ⟨i, h, rfl⟩ := e a
    exact ⟨i + 1, by omega, List.count_pos_iff.mpr (seen u h (by omega))⟩
  | succ d ih =>
    obtain ⟨b, l, v⟩ := ih
    obtain ⟨i, h, r⟩ := e b
    have w := window u x (Nat.le_refl a) l h
    refine ⟨i + 1, by omega, ?_⟩
    rw [end_part u (Nat.le_trans l h), List.count_append, r]
    simp
    omega

end OrdinalAnalysis.Bounded
