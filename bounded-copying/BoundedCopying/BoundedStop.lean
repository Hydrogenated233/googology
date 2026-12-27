import BoundedCopying.BoundedSubset

/-! Read from a position through the first excluded symbol after a
fixed common block. This length tends to infinity at high positions. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A B p q r t : Word}

structure Fence (d : Nat) (A B : Word) (u v : Stream) where
  m : Nat
  large : Whole B d (part v 0 m)
  rare : ∀ i ≥ m, ¬ Outside A B (v i)
  occurs : Often (fun i => Outside A B (u i))

theorem fence_for (s : Layout d A u) (conv : Converges u v) :
    ∃ B : Word, B.length < A.length ∧ Nonempty (Fence d A B u v) := by
  classical
  let B := A.filter (fun x => decide (Often (fun i => v i = x)))
  have mem (x : Nat) : x ∈ B ↔ x ∈ A ∧ Often (fun i => v i = x) := by simp [B]
  obtain ⟨m, h⟩ := large_block d (B := B) (v := v) (fun x e => ((mem x).mp e).2)
  have hits := s.missing conv h
  obtain ⟨i, _, y, q⟩ := hits 0
  have rare (x : Nat) (hx : x ∈ A) : ∃ N, ∀ i ≥ N, v i = x → x ∈ B := by
    by_cases o : Often (fun i => v i = x)
    · exact ⟨0, fun _ _ _ => (mem x).mpr ⟨hx, o⟩⟩
    obtain ⟨n, z⟩ := bounded o
    exact ⟨n, fun j l r => False.elim (z _ l r)⟩
  obtain ⟨n, k⟩ := finite_union A (fun x j => v j = x → x ∈ B) rare
  have top : Whole B d (part v 0 (m + n)) := fun z e =>
    Nat.lt_of_lt_of_le (h z e) (window v _ (Nat.le_refl _) (Nat.zero_le m) (by omega))
  exact ⟨B, shorter y q, ⟨⟨m + n, top, fun j l out => out.2 (k j (by omega) _ out.1 rfl), hits⟩⟩⟩

namespace Fence
variable (f : Fence d A B u v)

theorem exists_next (a : Nat) : ∃ j, f.m ≤ j ∧ Outside A B (u (a + j)) := by
  obtain ⟨i, l, h⟩ := f.occurs (a + f.m)
  exact ⟨i - a, by omega, by rwa [Nat.add_sub_of_le (by omega : a ≤ i)]⟩

noncomputable def halt (a : Nat) := by
  classical
  exact least (f.exists_next a)

theorem mark (a : Nat) : f.m ≤ f.halt a ∧ Outside A B (u (a + f.halt a)) := by
  classical
  exact least_spec (f.exists_next a)

theorem first {j : Nat} (l : f.m ≤ j) (h : Outside A B (u (a + j))) : f.halt a ≤ j := by
  classical
  exact least_le (f.exists_next a) ⟨l, h⟩

noncomputable def image (a : Nat) := part u a (a + f.halt a + 1)

theorem escape (e : Converges u v) (w : Word) :
    ∃ N, ∀ a ≥ N, High u a → f.image a ≠ w := by
  obtain ⟨N, g⟩ := e (w.length + 1)
  refine ⟨N, fun a l h r => ?_⟩
  have len := congrArg List.length r
  simp only [image, size] at len
  obtain ⟨m, p⟩ := f.mark a
  rw [g a l h _ (by omega)] at p
  exact f.rare _ m p

theorem left (e : ∀ j < n, u (a + j) = u (b + j)) (h : f.halt a < n) :
    f.halt b ≤ f.halt a := by
  obtain ⟨m, p⟩ := f.mark a
  exact f.first m (by rwa [←e _ h])

theorem compare (e : ∀ j < n, u (a + j) = u (b + j)) :
    f.image a = f.image b ∨ n ≤ f.halt a ∧ n ≤ f.halt b := by
  by_cases g : n ≤ f.halt a ∧ n ≤ f.halt b
  · exact .inr g
  have t : f.halt a = f.halt b := by
    have h := f.left e
    have l := f.left (a := b) (b := a) (n := n) (fun k v => (e k v).symm)
    omega
  left
  unfold image
  apply List.ext_getElem
  · simp; omega
  intro i li _
  rw [element, element]
  simp at li
  exact e _ (by omega)

end Fence
end OrdinalAnalysis.Bounded
