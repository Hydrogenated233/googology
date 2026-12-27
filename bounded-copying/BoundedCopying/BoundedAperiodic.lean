import BoundedCopying.BoundedHigh

/-! The limit seen at the high positions cannot be periodic. If it
were, the common maximal block would bound every later block of that
length. All high tails would then be identical. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A p q r s t : Word}

theorem aperiodic (many : Often (High u)) (conv : Converges u v) (p : Nat)
    (pos : 0 < p) (rep : ∀ k, v (p + k) = v k) : False := by
  obtain ⟨N, g⟩ := upper many conv p
  have reduce (k : Nat) (j : Nat) : v (p * k + j) = v j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show p * k + p + j = p + (p * k + j) by omega, rep, ih]
  have whole (a : Nat) (l : N ≤ a) (ha : High u a) (j : Nat) : u (a + j) = v j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      refine Nat.le_antisymm ?_ (lower many conv ha ih)
      let k := j / p
      let r := j % p
      have e : p * k + r = j := Nat.div_add_mod j p
      have lo : r < p := Nat.mod_lt j pos
      have sub : Agrees u v (a + p * k) r := by
        intro m hm
        rw [Nat.add_assoc, ih _ (by omega), reduce]
      have q := g _ (show N ≤ a + p * k by omega) _ lo sub
      rw [Nat.add_assoc, ←reduce k r, e] at q
      exact q
  obtain ⟨a, l, h⟩ := many N
  have val := whole a l h
  obtain ⟨M, f⟩ := h
  obtain ⟨b, r, e⟩ := many (M + N)
  obtain ⟨j, _, s⟩ := f b (by omega)
  rw [val, whole b (by omega) e] at s
  omega

theorem far (many : Often (High u)) (conv : Converges u v) (m : Nat) :
    ∃ N, ∀ a ≥ N, High u a → ∀ k, 0 < k → k ≤ m → ¬ High u (a + k) := by
  have sep (k : Nat) (pos : 0 < k) : ∃ N, ∀ a ≥ N, High u a → ¬ High u (a + k) := by
    apply Classical.byContradiction
    intro no
    apply aperiodic many conv k pos
    intro j
    obtain ⟨N, h⟩ := conv (k + j + 1)
    have witness : ∃ a ≥ N, High u a ∧ High u (a + k) := by
      apply Classical.byContradiction
      intro bad
      exact no ⟨N, fun a l p q => bad ⟨a, l, p, q⟩⟩
    obtain ⟨a, l, e, r⟩ := witness
    rw [← h a l e (k + j) (by omega), ← h (a + k) (by omega) r j (by omega), Nat.add_assoc]
  obtain ⟨N, b⟩ := finite_union (List.range m)
    (fun k a => High u a → ¬ High u (a + (k + 1))) (fun k _ => sep (k + 1) (by omega))
  refine ⟨N, fun a l p k pos hl => ?_⟩
  cases k with
  | zero => omega
  | succ k => exact b a l k (List.mem_range.mpr (by omega)) p

end OrdinalAnalysis.Bounded
