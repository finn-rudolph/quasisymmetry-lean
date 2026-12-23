module

public import QS.Proofs.CoreBinormalPlanes

/-! The scalar symbol test for the local jet bound. The real trace recurrence replaces
complex harmonic polynomials. We need four or more derivative slots. -/

public section
namespace QS.CoreBinormal.Scan.Jet
open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x n e b : E3} {W : Set E3} {f : E3 → ℝ} {d : ℕ} {P : Scan x}

/-- A symmetric transverse harmonic tensor killed by the mixed contraction e,n,n
vanishes, provided at least one further slot is available. -/
theorem harmonic_zero (h : P.Jet W d f) (hp : Plane n e b)
    (hb : ∀ l : List E3, l.length + 1 = d → P.sym f (b :: l) = 0)
    (ht : ∀ l : List E3, l.length + 2 = d →
      P.sym f (n :: n :: l) + P.sym f (e :: e :: l) = 0)
    (hm : ∀ l : List E3, l.length + 3 = d → P.sym f (e :: n :: n :: l) = 0)
    (hd : 4 ≤ d) (l : List E3) (hl : l.length = d) : P.sym f l = 0 := by
  have split (s : List E3) (hs : s.length + 1 = d) (v : E3)
      (h1 : P.sym f (n :: s) = 0) (h2 : P.sym f (e :: s) = 0) :
      P.sym f (v :: s) = 0 := by
    rw [h.resolve hp hs (hb s hs), h1, h2, mul_zero, mul_zero, add_zero]
  have rev (a u v : E3) (s : List E3) :
      P.sym f (a :: u :: v :: s) = P.sym f (v :: a :: u :: s) :=
    h.perm (List.perm_middle (l₁ := [a,u]) (l₂ := s) (a := v))
  have eee (s : List E3) (hs : s.length + 3 = d) : P.sym f (e :: e :: e :: s) = 0 := by
    have hh := ht (e :: s) (by simp; omega)
    rw [rev, hm s hs, zero_add] at hh
    exact hh
  have een (s : List E3) (hs : s.length + 3 = d) : P.sym f (n :: e :: e :: s) = 0 := by
    cases s with
    | nil => simp at hs; omega
    | cons v s =>
      simp only [List.length_cons] at hs
      rw [show P.sym f (n :: e :: e :: v :: s) = P.sym f (v :: n :: e :: e :: s) from
        h.perm (List.perm_middle (l₁ := [n,e,e]) (l₂ := s) (a := v))]
      apply split _ (by simp; omega)
      · rw [rev, hm _ (by simp; omega)]
      · rw [h.perm (List.Perm.cons e (List.Perm.swap _ _ (e :: s))),
          h.perm (List.Perm.cons e (List.Perm.cons e (List.Perm.swap _ _ s)))]
        exact eee _ (by simp; omega)
  have ee (s : List E3) (hs : s.length + 2 = d) : P.sym f (e :: e :: s) = 0 := by
    cases s with
    | nil => simp at hs; omega
    | cons v s =>
      simp only [List.length_cons] at hs
      rw [rev]
      exact split _ (by simp; omega) _ (een _ hs) (eee _ hs)
  have nn (s : List E3) (hs : s.length + 2 = d) : P.sym f (n :: n :: s) = 0 := by
    simpa only [ee s hs, add_zero] using ht s hs
  have en (s : List E3) (hs : s.length + 2 = d) : P.sym f (e :: n :: s) = 0 := by
    cases s with
    | nil => simp at hs; omega
    | cons v s =>
      simp only [List.length_cons] at hs
      rw [rev]
      apply split _ (by simp; omega)
      · rw [h.perm (List.Perm.swap _ _ (n :: s))]
        exact hm _ hs
      · exact ee _ (by simp; omega)
  match l with
  | [] => simp at hl; omega
  | [_] => simp at hl; omega
  | v :: w :: s =>
    simp only [List.length_cons] at hl
    apply split (w :: s) hl
    · rw [h.perm (List.Perm.swap _ _ s)]
      exact split (n :: s) hl _ (nn _ hl) (en _ hl)
    · rw [h.perm (List.Perm.swap _ _ s)]
      refine split (e :: s) hl _ ?_ (ee _ hl)
      rw [h.perm (List.Perm.swap _ _ s)]
      exact en _ hl

end QS.CoreBinormal.Scan.Jet
