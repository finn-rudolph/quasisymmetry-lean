module

public import QS.Proofs.AlgIsotropicArc
public import QS.Proofs.AngularHOneBranch
public import QS.Proofs.AlgFastBranchFaces
import QS.Proofs.AlgFastBranchSites
import QS.Proofs.AlgStarImage
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed image of `ParticularAlgebraicity`. Both choices of the imaginary unit give
the same equations on the stable section. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open StarSeries MomentField QS.Isotropic

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

private theorem boundary (p : AngularHOne.Frame A) {v i j : A}
    (e : v = p.c*i+p.l*j) : π p v = 0 := by
  rw [e,map_add,map_mul,map_mul,cut_c,cut_l,zero_mul,zero_mul,add_zero]

private theorem velocity (p : AngularHOne.Frame A) {v n i : A}
    (dx : v = p.x^2+p.c^2*(-p.l^2*n^2+n^2)-2*p.l*n*(p.c*i*p.t)-p.L*p.x) :
    π p v = π p ((p.x-p.L)*p.x) := by
  rw [dx]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,cut_c]
  ring

private theorem scaleRate (p : AngularHOne.Frame A) {v l W : A}
    (dw : v = (4-2*p.a-4*p.L-p.x)*W+p.c*l) :
    π p v = π p (QS.Isotropic.rate p*W) := by
  rw [dw,map_add,map_mul (π p) p.c,cut_c,zero_mul,add_zero]
  unfold QS.Isotropic.rate
  congr 1
  ring

variable {w : Polar}

theorem generatesFrame (u : Signed w) : Generates u.frame := by
  let B := Algebra.adjoin ℂ ({u.x₀,u.t₀,u.a₀,u.b₀,u.s₀,u.y₀,u.c₀,u.ℓ} : Set u.horizon)
  refine top_unique (fun z _ => u.induct₀ (fun x => x ∈ B)
    (fun _ _ => add_mem) (fun _ _ => mul_mem) B.algebraMap_mem ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z) <;>
    exact Algebra.subset_adjoin (by simp)

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
    {u : Signed (polar h)} (f : u.Regular)

theorem Regular.motion :
    Motion u.frame f.δ (profileD (constants d s)) := by
  obtain ⟨_,laws⟩ := f.laws
  refine ⟨u.generatesFrame,laws.core,?_,?_,?_,?_,?_⟩
  · rw [mul_assoc]; exact u.norm₀
  · exact fun hz => inv_ne_zero u.hp (congrArg Subtype.val hz)
  · exact velocity _ f.xEquation
  · obtain ⟨hq,_⟩ := lift_rows h.regular h.center h.particular h.rows
    obtain ⟨i,j,ha⟩ := Vanish.get (z :=
      8*f.δ u.a₀ + qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ (u.d₀ (constants d s)))
      (u.q_zero f.n (constants d s) hq)
    exact boundary u.frame ha
  obtain ⟨_,hs⟩ := lift_rows h.regular h.center h.particular h.rows
  obtain ⟨i,j,ha⟩ := Vanish.get (z :=
    24*f.δ u.s₀+sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ (u.d₀ (constants d s)) (f.δ u.a₀))
    (u.s_zero f.n (constants d s) hs (a' := f.δ u.a₀) rfl)
  exact boundary u.frame ha

private theorem pressure_form {w : Polar} {u : Signed w} (f : u.Regular) (v : ℕ → ℂ) :
    QS.Isotropic.corrected u.frame f.δ (profileD v) (StarSeries.profileH v) =
      4*f.remainder+u.x₀*u.y₀*product f v := by
  have hr := map_remainder (A := u.horizon) f (AlgHom.id ℂ u.horizon)
  simp only [AlgHom.id_apply] at hr
  rw [hr]
  simp only [QS.Isotropic.corrected,frame,product]


theorem Regular.system :
    QS.Isotropic.System u.frame f.δ (profileD (constants d s)) (StarSeries.profileH (constants d s)) := by
  obtain ⟨W,l,hW,hd⟩ := pole_exists f _ (m_row h)
  refine ⟨f.motion,W,?_,?_⟩
  · have hn : (polar h).n*algebraMap ℂ Germ (constants d s 3) = 1 := by
      change algebraMap ℂ Germ (d.profiles.n : ℂ)*algebraMap ℂ Germ ((d.profiles.n⁻¹ : ℝ) : ℂ) = 1
      rw [← map_mul,← Complex.ofReal_mul,mul_inv_cancel₀ h.regular.transverse,
        Complex.ofReal_one,map_one]
    have ha : constants d s 19 = 0 :=
      Complex.ofReal_eq_zero.mpr (h.particular 1 1 (by decide)
        (by exact ⟨by decide,by decide,rfl⟩) s h.center).1
    obtain ⟨i,j,hij⟩ := mixed_remainder f _ hn ha (m_row h) W hW
    rw [pressure_form,← add_assoc]
    exact boundary u.frame hij
  exact scaleRate u.frame hd

theorem tilted_prime (u : Signed (polar h)) (r : Rigid) {Q : Ideal u.horizon}
    (pr : Q.IsPrime) (hq : u.frame.tilt ≤ Q) : u.x₀ ∈ Q := by
  let _ := u.finite
  have f : u.Regular := ⟨u.horizon.algebraMap_mem (d.profiles.n : ℂ),u.accelerations.1,u.accelerations.2⟩
  exact f.system.exclusion r pr hq

end
end QS.ParticularAlg.Fast.Branch.Signed
