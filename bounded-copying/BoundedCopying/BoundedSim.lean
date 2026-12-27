import BoundedCopying.BoundedStop

/-! From the common initial block to the first excluded letter,
every further copy starts inside the block or later. A proper
prefix, a lowered terminal, and a copy are all real moves of the
smaller relation. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A B p q r t : Word}

abbrev Falls (d : Nat) (B : Word) := Relation.TransGen (Move d B)

theorem Falls.shorten {w : Word} (h : Falls d B t (p ++ [x]))
    (e : p ++ [x] <+: w) : Falls d B t w := by
  obtain ⟨l, rfl⟩ := e
  induction l generalizing p x with
  | nil => simpa using h
  | cons z l ih =>
    have r : Falls d B t (p ++ [x] ++ [z]) := h.tail (.cut (List.prefix_refl _))
    simpa using ih r

namespace Layout
variable (s : Layout d A u)

theorem next_copy (s : Layout d A u) (h : u (s.atPos i) < x)
    (inside : u (s.atPos i) ∈ B) (l : a ≤ s.atPos i - s.len i) :
    ∃ y, u (s.atPos (i + 1)) < y ∧ Move d B (part u a (s.atPos (i + 1)) ++ [y])
      (part u a (s.atPos i) ++ [x]) := by
  obtain ⟨_, y, ⟨_, _, _, _, _, rep⟩, lt⟩ := s.region i
  obtain ⟨_, eq, cap, _⟩ := s.info i
  have e := s.prior i
  have p := s.positive i
  have head : (part u (s.atPos i - s.len i) (s.atPos i)).head? = some (u (s.atPos i)) := by
    rw [front u (by omega), List.head?_cons, eq]
  have small : Patch d B x (part u (s.atPos i - s.len i) (s.atPos i))
      (part u (s.atPos i) (s.atPos (i + 1)) ++ [y]) := ⟨_, inside, h, head, cap, rep⟩
  refine ⟨y, lt, ?_⟩
  rw [join u (show a ≤ s.atPos i by omega) (Nat.le_of_lt (s.growth i)),
    join u l (Nat.sub_le _ _), List.append_assoc _ (part u (s.atPos i) (s.atPos (i + 1))) [y]]
  exact .grow small

theorem simulate (s : Layout d A u) (f : Fence d A B u v) {i x : Nat}
    (whole : Whole B d (part u a (a + f.m)))
    (start : a + f.m ≤ s.atPos i) (stop : s.atPos i ≤ a + f.halt a)
    (gt : u (s.atPos i) < x) :
    Falls d B (f.image a) (part u a (s.atPos i) ++ [x]) := by
  by_cases endNow : s.atPos i = a + f.halt a
  · rw [Fence.image, ←endNow, end_part u (by omega)]
    exact .single (.small gt)
  have inside : u (s.atPos i) ∈ B := by
    apply Classical.byContradiction
    intro bad
    have eq : a + (s.atPos i - a) = s.atPos i := by omega
    have t := f.first (a := a) (j := s.atPos i - a) (by omega)
      (by rw [eq]; exact ⟨(s.info i).1, bad⟩)
    omega
  have l : a ≤ s.atPos i - s.len i := by
    apply Classical.byContradiction
    intro h
    have b := window u (u (s.atPos i)) (show s.atPos i - s.len i ≤ a by omega)
      (Nat.le_add_right _ _) start
    exact Nat.not_lt_of_le (Nat.le_trans b (s.info i).2.2.1) (whole _ inside)
  obtain ⟨y, g, move⟩ := s.next_copy gt inside l
  have grow := s.growth i
  by_cases late : s.atPos (i + 1) ≤ a + f.halt a
  · exact (s.simulate f (i := i + 1) (x := y) whole (by omega) late g).tail move
  have pref : f.image a <+: part u a (s.atPos (i + 1)) := by
    rw [Fence.image, join u (Nat.le_succ_of_le (Nat.le_add_right a (f.halt a)))
      (show a + f.halt a + 1 ≤ s.atPos (i + 1) by omega)]
    exact List.prefix_append _ _
  exact (Relation.TransGen.single (Move.cut pref)).tail move
termination_by a + f.halt a - s.atPos i
decreasing_by omega

theorem compare_parent (s : Layout d A u) (f : Fence d A B u v)
    (l : s.atPos 0 ≤ a) (ag : Agrees u v a f.m)
    (space : a + f.m ≤ s.atPos (s.stage a + 1)) :
    f.image a = f.image (s.parent a) ∨ Falls d B (f.image a) (f.image (s.parent a)) := by
  obtain ⟨p, q⟩ := s.bounds l
  let j := s.stage a
  let m := s.atPos (j + 1) - a
  have len : s.len j ≤ a := Nat.le_trans (s.prior j) p
  change a < s.atPos (j + 1) at q
  have eq (i : Nat) (h : i < m) : u (a + i) = u (s.parent a + i) := by
    rw [show s.parent a + i = a + i - s.len j by
      change a - s.len j + i = a + i - s.len j
      omega]
    exact (s.info j).2.2.2.1 _ (Nat.le_trans p (Nat.le_add_right a i)) (by unfold m at h; omega)
  rcases f.compare eq with same | ⟨ha, hb⟩
  · exact .inl same
  right
  have whole : Whole B d (part u a (a + f.m)) := by rw [agree_part ag]; exact f.large
  change a + f.m ≤ s.atPos (j + 1) at space
  have first := s.simulate f (i := j + 1) whole space (by unfold m at ha; omega) (s.info j).2.2.2.2
  have pre : part u a (s.atPos (j + 1)) ++ [u (s.atPos (j + 1) - s.len j)] <+:
      f.image (s.parent a) := by
    have pos : s.parent a + m = s.atPos (j + 1) - s.len j := by
      change a - s.len j + (s.atPos (j + 1) - a) = _
      omega
    have same : part u a (s.atPos (j + 1)) = part u (s.parent a) (s.parent a + m) := by
      apply List.ext_getElem
      · simp [m]
      intro i li _
      rw [element, element]
      exact eq i (by simpa [m] using li)
    rw [same, ←pos, ←end_part u (Nat.le_add_right _ _), Fence.image]
    exact ⟨_, (join u (show s.parent a ≤ s.parent a + m + 1 by omega)
      (show s.parent a + m + 1 ≤ s.parent a + f.halt (s.parent a) + 1 by omega)).symm⟩
  exact Falls.shorten first pre

end Layout
end OrdinalAnalysis.Bounded
