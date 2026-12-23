module

public import QS.Proofs.AlgFastBranchJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The linear test at (F). We give a spanning set of eigenforms,
so this also proves semisimplicity after imposing additional tangent
relations in the surface ring. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}

private def Good (p : Fixed A) (x : A) : Prop :=
  Above (p.jet 2) 1 (p.q 2 x) ∧ p.jet 2 (p.part 2 1 (p.q 2 x)) = p.part 2 1 (p.q 2 x)

private theorem Good.add {x y : A} (h : Good p x) (h' : Good p y) : Good p (x+y) := by
  constructor
  · rw [map_add]; exact .add h.1 h'.1
  rw [map_add,map_add,map_add,h.2,h'.2]

private theorem Good.scale {x : A} (h : Good p x) (c : ℂ) : Good p (c • x) := by
  constructor
  · rw [map_smul]
    suffices ∀ y, Above (p.jet 2) 1 y → Above (p.jet 2) 1 (c • y) from this _ h.1
    intro y hy
    induction hy with
    | pure he hw => exact .pure he (hw.smul c)
    | add _ _ ih jh => rw [smul_add]; exact .add ih jh
  rw [map_smul,map_smul,Derivation.map_smul,h.2]

private theorem Good.eigen {x : A} (i : ℕ) (hi : 1 ≤ i)
    (h : p.jet 2 (p.q 2 x) = (i : A ⧸ p.m^2) * p.q 2 x) : Good p x := by
  let _ := p.finite 2
  have he : p.jet 2 (p.q 2 x) = (i : ℂ) • p.q 2 x := by rw [h,Algebra.smul_def,map_natCast]
  have hw : Weight (p.jet 2) i (p.q 2 x) := .eigen he
  refine ⟨.pure hi hw,?_⟩
  change p.jet 2 (proj (p.jet 2) 1 (p.q 2 x)) = proj (p.jet 2) 1 (p.q 2 x)
  rcases eq_or_ne i 1 with rfl|hne
  · rw [Nat.cast_one] at hw he
    rw [hw.proj_same,he,one_smul]
  rw [hw.proj_ne (by exact_mod_cast hne),map_zero]

private theorem positive_of_span (S : Set A) (hS : Ideal.span S ≤ p.m)
    (hc : p.m ≤ Ideal.span S ⊔ p.m^2)
    (he : ∀ x ∈ S, Good p x) : p.Positive := by
  have hg (x : A) (hx : x ∈ p.m) : Good p x := by
    obtain ⟨y,hy,t,ht,rfl⟩ := Submodule.mem_sup.mp (hc hx)
    suffices hh : Good p y by unfold Good; rw [map_add,p.vanish.mpr ht,add_zero]; exact hh
    have hh : y ∈ Submodule.span A S := hy
    clear hx hy
    suffices y ∈ p.m ∧ Good p y from this.2
    induction hh using Submodule.span_induction with
    | mem x hx => exact ⟨hS (Ideal.subset_span hx),he x hx⟩
    | zero => exact ⟨zero_mem _,Good.eigen 1 le_rfl (by simp)⟩
    | add _ _ _ _ ih jh => exact ⟨add_mem ih.1 jh.1,ih.2.add jh.2⟩
    | smul a x _ ih =>
      obtain ⟨c,hc⟩ := p.residue a
      have hz : p.q 2 (a • x) = p.q 2 (c • x) := by
        rw [smul_eq_mul, Algebra.smul_def,← sub_eq_zero, ← map_sub,← sub_mul]
        apply p.vanish.mpr
        rw [sq]
        exact Ideal.mul_mem_mul hc ih.1
      exact ⟨p.m.mul_mem_left _ ih.1,by unfold Good; rw [hz]; exact ih.2.scale c⟩
  refine ⟨fun x hx => (hg x hx).1,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := p.onto 2 x
  obtain ⟨c,hc⟩ := p.residue a
  have he' : p.part 2 1 (p.q 2 (algebraMap ℂ A c)) = 0 := by
    let _ := p.finite 2
    rw [(p.q 2).commutes]
    exact (Weight.scalar (p.jet 2) c).proj_ne zero_ne_one
  simpa only [map_sub,he',sub_zero] using (hg _ hc).2

/-- The seven coordinates here are centered x,t,a−1,b,s,Y+4,c, with signed angular variables. The
last coordinate can equally be the parameter z. -/
structure Matrix (p : Fixed A) (x v a b s y c : A) : Prop where
  members : Ideal.span {x,v,a,b,s,y,c} ≤ p.m
  generate : p.m ≤ Ideal.span {x,v,a,b,s,y,c} ⊔ p.m^2
  dx : p.jet 2 (p.q 2 x) = p.q 2 x
  dv : p.jet 2 (p.q 2 v) = p.q 2 b
  da : 4 * p.jet 2 (p.q 2 a) = 8 * p.q 2 x + 12 * p.q 2 a + p.q 2 y
  db : p.jet 2 (p.q 2 b) = p.q 2 b - p.q 2 s
  ds : p.jet 2 (p.q 2 s) = -12 * p.q 2 v + 12 * p.q 2 b + 7 * p.q 2 s
  dy : p.jet 2 (p.q 2 y) = -8 * p.q 2 x - 8 * p.q 2 a
  dc : p.jet 2 (p.q 2 c) = p.q 2 c

private theorem Good.sub {x y : A} (h : Good p x) (h' : Good p y) : Good p (x-y) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

private theorem Good.mult {x : A} (h : Good p x) (n : ℕ) : Good p ((n:A)*x) := by
  simpa only [Algebra.smul_def,map_natCast] using h.scale n

private theorem Good.cancel {x : A} {n : ℕ} (hn : n ≠ 0) (h : Good p ((n:A)*x)) : Good p x := by
  have he : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← map_natCast (algebraMap ℂ A) n, ← Algebra.smul_def] at h
  simpa only [inv_smul_smul₀ he] using h.scale (n:ℂ)⁻¹

private theorem deriv_nat {B : Type} [CommRing B] [Algebra ℂ B] (D : Derivation ℂ B B)
    (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : B) = 0 := D.map_natCast n

theorem Matrix.positive {x v a b s y c : A} (w : Matrix p x v a b s y c) : p.Positive := by
  have hx : Good p x := Good.eigen 1 le_rfl (by rw [w.dx,Nat.cast_one,one_mul])
  have hc : Good p c := Good.eigen 1 le_rfl (by rw [w.dc,Nat.cast_one,one_mul])
  have ha₁ : Good p (4*a+y) := by
    apply Good.eigen 1 le_rfl
    simp only [map_add,map_mul,map_ofNat,Derivation.leibniz,deriv_nat,
      smul_eq_mul,mul_zero,add_zero,Nat.cast_one,one_mul]
    linear_combination w.da + w.dy
  have ha₂ : Good p (8*a+y+8*x) := by
    apply Good.eigen 2 (by decide)
    simp only [map_add,map_mul,map_ofNat,Derivation.leibniz,deriv_nat,
      smul_eq_mul,mul_zero,add_zero,Nat.cast_ofNat]
    linear_combination 2*w.da + w.dy + 8*w.dx
  have ha : Good p a := by
    apply Good.cancel (by decide : 4 ≠ (0:ℕ))
    convert (ha₂.sub (hx.mult 8)).sub ha₁ using 1
    push_cast
    ring
  have hy : Good p y := by
    simpa using ha₁.sub (ha.mult 4)
  have hv₁ : Good p (6*b+s-12*v) := by
    apply Good.eigen 1 le_rfl
    simp only [map_sub,map_add,map_mul,map_ofNat,Derivation.leibniz,deriv_nat,
      smul_eq_mul,mul_zero,add_zero,Nat.cast_one,one_mul]
    linear_combination 6*w.db + w.ds - 12*w.dv
  have hv₃ : Good p (4*b+s-4*v) := by
    apply Good.eigen 3 (by decide)
    simp only [map_sub,map_add,map_mul,map_ofNat,Derivation.leibniz,deriv_nat,
      smul_eq_mul,mul_zero,add_zero,Nat.cast_ofNat]
    linear_combination 4*w.db + w.ds - 4*w.dv
  have hv₄ : Good p (3*b+s-3*v) := by
    apply Good.eigen 4 (by decide)
    simp only [map_sub,map_add,map_mul,map_ofNat,Derivation.leibniz,deriv_nat,
      smul_eq_mul,mul_zero,add_zero,Nat.cast_ofNat]
    linear_combination 3*w.db + w.ds - 3*w.dv
  have hv : Good p v := by
    apply Good.cancel (by decide : 6 ≠ (0:ℕ))
    convert ((hv₃.sub hv₄).mult 2).sub (hv₁.sub hv₃) using 1
    push_cast
    ring
  have hb : Good p b := by
    convert (hv₃.sub hv₄).add hv using 1
    ring
  have hs : Good p s := by
    convert (hv₄.add (hv.mult 3)).sub (hb.mult 3) using 1
    push_cast
    ring
  apply positive_of_span _ w.members w.generate
  intro t ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end

end QS.ParticularAlg.Fast.Branch.Fixed
