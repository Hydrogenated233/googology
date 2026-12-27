import BoundedCopying.BoundedWords

/-! A high position has a tail lexicographically larger than every
sufficiently late tail. No well - order of streams is assumed. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A p q r s t : Word}

def Greater (u : Stream) (a b : Nat) :=
  ∃ j, (∀ i < j, u (a + i) = u (b + i)) ∧ u (b + j) < u (a + j)

def High (u : Stream) (a : Nat) := ∃ N, ∀ b ≥ N, Greater u a b

theorem Greater.trans (p : Greater u a b) (q : Greater u b c) : Greater u a c := by
  obtain ⟨i, hi, e⟩ := p
  obtain ⟨j, hj, d⟩ := q
  refine ⟨min i j, fun k l => (hi k (by omega)).trans (hj k (by omega)), ?_⟩
  rcases Nat.lt_trichotomy i j with l | rfl | l
  · rw [Nat.min_eq_left (Nat.le_of_lt l), ←hj _ l]; exact e
  · rw [Nat.min_self]; omega
  rw [Nat.min_eq_right (Nat.le_of_lt l), hi _ l]; exact d

theorem Greater.high (h : Greater u a b) (s : High u b) : High u a := by
  obtain ⟨N, e⟩ := s
  exact ⟨N, fun j l => h.trans (e j l)⟩

theorem Greater.extend (h : Greater u b c) (n : ¬ Greater u b a) : Greater u a c := by
  by_cases e : Greater u a b
  · exact e.trans h
  have same (i : Nat) : u (a + i) = u (b + i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      exact Nat.le_antisymm (Nat.le_of_not_lt (fun l => e ⟨i, ih, l⟩))
        (Nat.le_of_not_lt (fun l => n ⟨i, fun j hj => (ih j hj).symm, l⟩))
  obtain ⟨j, p, l⟩ := h
  exact ⟨j, fun i t => (same i).trans (p i t), by rw [same]; exact l⟩

theorem peak (u : Stream) (a k : Nat) :
    ∃ m ≥ a, ∀ i, a ≤ i → i < k → ¬ Greater u i m := by
  induction k with
  | zero => exact ⟨a, (Nat.le_refl _), by intros; omega⟩
  | succ k ih =>
    obtain ⟨m, l, h⟩ := ih
    by_cases e : a ≤ k ∧ Greater u k m
    · refine ⟨k, e.1, fun i lo hi p => ?_⟩
      have ne : i ≠ k := by
        rintro rfl
        obtain ⟨_, _, x⟩ := p
        omega
      exact h i lo (by omega) (p.trans e.2)
    refine ⟨m, l, fun i lo hi p => ?_⟩
    by_cases w : i = k
    · subst i; exact e ⟨lo, p⟩
    exact h i lo (by omega) p

theorem plentiful (P : Nat → Nat)
    (ends : ∀ B, ∃ N, ∀ j ≥ N, B ≤ P j)
    (above : ∀ j ≥ n, P j < j ∧ Greater u (P j) j) : Often (High u) := by
  intro L
  obtain ⟨M, h⟩ := ends L
  obtain ⟨m, l, e⟩ := peak u L (M + n)
  refine ⟨m, l, M + n, ?_⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    obtain ⟨r, q⟩ := above j (by omega)
    by_cases v : M + n ≤ P j
    · exact (ih _ r v).trans q
    exact q.extend (e _ (h j (by omega)) (by omega))

theorem early_bound (e : Greater u a b)
    (l : ∀ i < j, u (a + i) = u (b + i)) : u (b + j) ≤ u (a + j) := by
  obtain ⟨k, h, z⟩ := e
  rcases Nat.lt_trichotomy k j with p | rfl | p
  · rw [l _ p] at z; omega
  · exact Nat.le_of_lt z
  exact Nat.le_of_eq (h j p).symm

def Agrees (u v : Stream) (a m : Nat) := ∀ j < m, u (a + j) = v j

def Converges (u v : Stream) :=
  ∀ m, ∃ N, ∀ a ≥ N, High u a → Agrees u v a m

theorem compact (many : Often (High u)) : ∃ v, Converges u v := by
  classical
  have point (i : Nat) : ∃ x N, ∀ a ≥ N, High u a → u (a + i) = x := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have pair : ∃ N, ∀ a ≥ N, High u a → ∀ b ≥ N, High u b →
          ∀ j < i, u (a + j) = u (b + j) := by
        have each (j : Nat) (hj : j ∈ List.range i) :
            ∃ N, ∀ n ≥ N, High u n → u (n + j) = (ih j (List.mem_range.mp hj)).choose :=
          (ih j (List.mem_range.mp hj)).choose_spec
        have aligned (j : Nat) (hj : j ∈ List.range i) :
            ∃ N, ∀ n ≥ N, High u n → u (n + j) = if l : j < i then (ih j l).choose else 0 := by
          simpa [List.mem_range.mp hj] using each j hj
        obtain ⟨N, g⟩ := finite_union (List.range i)
          (fun j n => High u n → u (n + j) = if l : j < i then (ih j l).choose else 0) aligned
        exact ⟨N, fun a l h b z k j hj =>
          (g a l j (List.mem_range.mpr hj) h).trans (g b z j (List.mem_range.mpr hj) k).symm⟩
      obtain ⟨N, e⟩ := pair
      have occ : ∃ x, ∃ a ≥ N, High u a ∧ u (a + i) = x := by
        obtain ⟨a, l, h⟩ := many N
        exact ⟨_, a, l, h, rfl⟩
      obtain ⟨a, l, h, r⟩ := least_spec occ
      obtain ⟨M, g⟩ := h
      refine ⟨least occ, M + N, fun b w z => ?_⟩
      have y := early_bound (g b (by omega)) (e a l ⟨M, g⟩ b (by omega) z)
      exact Nat.le_antisymm (r ▸ y) (least_le occ ⟨b, by omega, z, rfl⟩)
  let v (i : Nat) := (point i).choose
  refine ⟨v, fun m => ?_⟩
  obtain ⟨N, h⟩ := finite_union (List.range m) (fun i a => High u a → u (a + i) = v i)
    (fun i _ => (point i).choose_spec)
  exact ⟨N, fun a l z i t => h a l i (List.mem_range.mpr t) z⟩

theorem lower (many : Often (High u)) (conv : Converges u v)
    (h : High u a) (e : Agrees u v a j) : v j ≤ u (a + j) := by
  obtain ⟨N, w⟩ := conv (j + 1)
  obtain ⟨B, b⟩ := h
  obtain ⟨s, l, y⟩ := many (N + B)
  have t := w s (by omega) y
  rw [←t j (by omega)]
  exact early_bound (b s (by omega)) (fun i p => (e i p).trans (t i (by omega)).symm)

theorem upper (many : Often (High u)) (conv : Converges u v) (m : Nat) :
    ∃ N, ∀ a ≥ N, ∀ j < m, Agrees u v a j → u (a + j) ≤ v j := by
  obtain ⟨N, w⟩ := conv m
  obtain ⟨s, l, y⟩ := many N
  have t := w s l y
  obtain ⟨B, b⟩ := y
  refine ⟨B, fun a q j r e => ?_⟩
  rw [←t j r]
  exact early_bound (b a q) (fun i p => (t i (by omega)).trans (e i p).symm)

end OrdinalAnalysis.Bounded
