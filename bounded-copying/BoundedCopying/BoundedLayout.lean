import BoundedCopying.BoundedMove

/-! Extract a growing infinite word from a minimal inaccessible tip.
It is an auxiliary word. Its increasing prefixes need not be a path
of the original relation. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A p q r s t : Word}

structure Layout (d : Nat) (A : Word) (u : Stream) where
  atPos : Stream
  len : Stream
  growth : ∀ i, atPos i < atPos (i + 1)
  positive : ∀ i, 0 < len i
  prior : ∀ i, len i ≤ atPos i
  region : ∀ i, ∃ x y, Patch d A x (part u (atPos i - len i) (atPos i))
                (part u (atPos i) (atPos (i + 1)) ++ [y]) ∧ u (atPos (i + 1)) < y

theorem trace (h : Nonempty (Tip d A)) :
    ∃ f : Nat → Tip d A, ∀ i, Follows (f i) (f (i + 1)) := by
  classical
  let f := Nat.rec (motive := fun _ => Tip d A) (Classical.choice h) (fun _ a => (continuing a).choose)
  exact ⟨f, fun i => (continuing (f i)).choose_spec⟩

theorem realization (f : Nat → Word) (step : ∀ i, f i <+: f (i + 1))
    (inc : ∀ i, (f i).length < (f (i + 1)).length) :
    ∃ u : Stream, ∀ i, part u 0 (f i).length = f i := by
  have ext (i j : Nat) (l : i ≤ j) : f i <+: f j := by
    induction j, l using from_le with
    | base => exact List.prefix_refl _
    | succ j _ ih => exact ih.trans (step j)
  have enough (i : Nat) : i ≤ (f i).length := by
    induction i with
    | zero => omega
    | succ i ih => have := inc i; omega
  let u (i : Nat) := (f (i + 1))[i]'(enough (i + 1))
  refine ⟨u, fun i => List.ext_getElem (by simp) ?_⟩
  intro j hj lj
  rw [element, Nat.zero_add]
  rcases Nat.le_total (j + 1) i with l | l
  · exact (ext _ _ l).getElem (enough (j + 1))
  exact ((ext _ _ l).getElem lj).symm

theorem layout_of_tip (e : Nonempty (Tip d A)) : ∃ u, Nonempty (Layout d A u) := by
  obtain ⟨f, h⟩ := trace e
  let n (i : Nat) := (f i).stem.length
  have grow (i : Nat) : n i < n (i + 1) := by
    obtain ⟨_, _, _, _, _, q, l, _⟩ := h i
    simp [n, q, l]
  have ext (i : Nat) : (f i).stem <+: (f (i + 1)).stem := by
    obtain ⟨_, _, r, _, _, q, _⟩ := h i
    exact ⟨r, q.symm⟩
  obtain ⟨u, r⟩ := realization (fun i => (f i).stem) ext grow
  change ∀ i, part u 0 (n i) = (f i).stem at r
  have add (i : Nat) {q : Word} (e : (f (i + 1)).stem = (f i).stem ++ q) :
      part u (n i) (n (i + 1)) = q := by
    have s := r (i + 1)
    rw [join u (Nat.zero_le (n i)) (Nat.le_of_lt (grow i)), r, e] at s
    exact List.append_cancel_left s
  have low (i : Nat) : u (n i) < (f i).last := by
    obtain ⟨p, b, q, y, _, e, _, _, z, _, zl, a, _, v⟩ := h i
    have qh := add i e
    rw [front u (grow i)] at qh
    rw [←qh] at v
    obtain ⟨t, w⟩ := v
    cases b with
    | nil => contradiction
    | cons m b =>
      simp at a w
      omega
  have block (i : Nat) : ∃ l, 0 < l ∧ l ≤ n i ∧ ∃ x y,
        Patch d A x (part u (n i - l) (n i)) (part u (n i) (n (i + 1)) ++ [y]) ∧
        u (n (i + 1)) < y := by
    obtain ⟨p, b, q, y, stem, next, _, sm, pat⟩ := h i
    have size : n i = p.length + b.length := by simp [n, stem]
    have pos : 0 < b.length := by
      obtain ⟨z, _, _, v, _⟩ := pat
      cases b <;> simp_all only [List.head?_nil, List.length_cons, Nat.zero_lt_succ,
        reduceCtorEq]
    have which : part u (n i - b.length) (n i) = b := by
      have eq := r i
      rw [join u (Nat.zero_le (n i - b.length)) (Nat.sub_le _ _), stem] at eq
      exact (List.append_inj eq (by simp; omega)).2
    exact ⟨b.length, pos, by omega, (f i).last, y, by rw [which, add i next]; exact pat,
      Nat.lt_of_lt_of_le (low _) sm⟩
  let len (i : Nat) := (block i).choose
  exact ⟨u, ⟨⟨n, len, grow, fun i => (block i).choose_spec.1, fun i => (block i).choose_spec.2.1,
      fun i => (block i).choose_spec.2.2⟩⟩⟩

end OrdinalAnalysis.Bounded
