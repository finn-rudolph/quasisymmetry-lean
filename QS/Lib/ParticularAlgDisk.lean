module

public import QS.Lib.PressureInputSources

/-! Coefficient closure in an arbitrary differential ring of axial
functions. Only the radial source needs a truncated version. -/

@[expose] public section

namespace QS.ParticularAlg.Disk

open Pressure PressureInput

noncomputable section

structure Ring where
  A : Subring (ℝ → ℝ)
  real : ∀ c : ℝ, (fun _ => c) ∈ A
  D : ∀ {f}, f ∈ A → deriv f ∈ A

variable {B : Ring} {f g : Poly}

def All (B : Ring) (f : Poly) : Prop := ∀ e, f.coeff e ∈ B.A

namespace All

theorem axial {a} (ha : a ∈ B.A) : All B (Pressure.axial a) := by
  intro e
  rw [Pressure.axial, MvPolynomial.coeff_C]
  split
  · exact ha
  · exact zero_mem _

theorem scalar (c : ℝ) : All B (Pressure.scalar c) := axial (B.real _)

theorem zero : All B 0 := by
  intro e
  rw [AddMonoidAlgebra.coeff_zero]
  exact zero_mem _

theorem one : All B 1 := by simpa [Pressure.axial] using axial (B := B) (one_mem B.A)

theorem var (i : Fin 2) : All B (MvPolynomial.X i) := by
  intro e
  rw [MvPolynomial.coeff_X]
  split
  · exact one_mem _
  · exact zero_mem _

theorem u : All B Pressure.u := var _
theorem v : All B Pressure.v := var _

theorem add (hf : All B f) (hg : All B g) : All B (f+g) := by
  intro e
  rw [coeff_add']
  exact add_mem (hf _) (hg _)

theorem neg (hf : All B f) : All B (-f) := by
  intro e
  rw [AddMonoidAlgebra.coeff_neg]
  exact neg_mem (hf _)

theorem sub (hf : All B f) (hg : All B g) : All B (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : All B f) (hg : All B g) : All B (f*g) := by
  classical
  intro e
  rw [MvPolynomial.coeff_mul]
  exact B.A.sum_mem fun _ _ => mul_mem (hf _) (hg _)

theorem pow (hf : All B f) (m : ℕ) : All B (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ m ih => rw [pow_succ]; exact ih.mul hf

theorem cast (m : ℕ) : All B (m : Poly) := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ m ih =>
    rw [Nat.cast_succ]
    exact ih.add one

theorem num (m : ℕ) [m.AtLeastTwo] : All B (ofNat(m)) := cast m

theorem sum {ι} {S : Finset ι} {F : ι → Poly} (h : ∀ i ∈ S, All B (F i)) :
    All B (∑ i ∈ S, F i) := by
  intro e
  rw [MvPolynomial.coeff_sum]
  exact B.A.sum_mem fun i hi => h i hi _

theorem part (hf : All B f) (m : ℕ) : All B (degreePart f m) := by
  intro e
  rw [degreePart, MvPolynomial.coeff_homogeneousComponent]
  split
  · exact hf _
  · exact zero_mem _

theorem through (hf : All B f) (m : ℕ) : All B (Pressure.through f m) :=
  sum fun _ _ => hf.part _

theorem D (hf : All B f) : All B (Pressure.D f) := by
  intro e
  rw [coeff_D_any]
  exact B.D (hf _)

theorem partialD (hf : All B f) (i : Fin 2) : All B (MvPolynomial.pderiv i f) := by
  intro e
  rw [MvPolynomial.coeff_pderiv]
  exact mul_mem (hf _) (add_mem (natCast_mem _ _) (one_mem _))

theorem du (hf : All B f) : All B (Pressure.du f) := hf.partialD _
theorem dv (hf : All B f) : All B (Pressure.dv f) := hf.partialD _
theorem R (hf : All B f) : All B (Pressure.R f) := (u.mul hf.dv).sub (v.mul hf.du)

theorem integral (hf : All B f) : All B (integralV f) := by
  intro e
  rw [← key_eq e]
  cases e 1 with
  | zero => rw [coeff_integralV_zero]; exact zero_mem _
  | succ j =>
    have h : (integralV f).coeff (key (e 0) (j+1)) =
        f.coeff (key (e 0) j) * (fun _ => ((j:ℝ)+1)⁻¹) := by
      funext l
      rw [coeff_integralV, div_eq_mul_inv]
      rfl
    rw [h]
    exact mul_mem (hf _) (B.real _)

end All

/-- Exceptional terms start in degree n. -/
def Below (B : Ring) (n : ℕ) (f : Poly) : Prop :=
  ∃ g h, All B g ∧ LowZero n h ∧ f = g+h

namespace Below

variable {m n : ℕ}

theorem full (h : All B f) : Below B n f :=
  ⟨f, 0, h, fun _ _ _ => by rw [AddMonoidAlgebra.coeff_zero]; rfl, (add_zero _).symm⟩

theorem high (h : LowZero n f) : Below B n f := ⟨0, f, All.zero, h, (zero_add _).symm⟩

theorem add (hf : Below B n f) (hg : Below B n g) : Below B n (f+g) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  obtain ⟨c,d,hc,hd,rfl⟩ := hg
  exact ⟨_, _, ha.add hc, hb.add hd, add_add_add_comm _ _ _ _⟩

theorem sub (hf : Below B n f) (hg : Below B n g) : Below B n (f-g) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  obtain ⟨c,d,hc,hd,rfl⟩ := hg
  exact ⟨_, _, ha.sub hc, hb.sub hd, add_sub_add_comm _ _ _ _⟩

theorem scale (hf : All B f) (h : LowZero m f) (hg : Below B n g) : Below B (m+n) (f*g) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hg
  exact ⟨_, _, hf.mul ha, h.mul hb, mul_add _ _ _⟩

theorem mul (hf : All B f) (hg : Below B n g) : Below B n (f*g) := by
  simpa only [zero_add] using scale hf (lowZero_zero_deg _) hg

theorem du (hf : Below B (n+1) f) : Below B n (Pressure.du f) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  exact ⟨_, _, ha.du, hb.du, map_add (MvPolynomial.pderiv 0) a b⟩

theorem dv (hf : Below B (n+1) f) : Below B n (Pressure.dv f) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  exact ⟨_, _, ha.dv, hb.dv, map_add (MvPolynomial.pderiv 1) a b⟩

theorem part (hf : Below B n f) (hm : m < n) : All B (degreePart f m) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  intro e
  rw [degreePart, MvPolynomial.coeff_homogeneousComponent, coeff_add']
  split
  · rename_i he
    rw [hb.coeff e (he.trans_lt hm), add_zero]
    exact ha _
  · exact zero_mem _

end Below

end

end QS.ParticularAlg.Disk
