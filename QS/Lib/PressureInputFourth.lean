module

public import QS.Lib.PressureQuarticSources
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum

/-! Fourth-degree angular mean and inverse on pressure input tables.
These operations also apply to constant geometry with no conic chart. -/

@[expose] public section

namespace QS.Quartic.Ellipse

open QS.Cert PressureInput PressureQuartic

noncomputable section

def mean4 (s : OTab) : OTab :=
  mulO 4 (cstO 8 [(1,0)])
    (addO (addO (mulO 4 (cO [(3,0)]) (coeffO 4 0 s)) (coeffO 2 2 s))
      (mulO 4 (cO [(3,0)]) (coeffO 0 4 s)))

def ang4 (f : OTab) : OTab :=
  subO (subO (subO (negO (RO (hcO 1 f))) (mulO 4 (cstO 4 [(1,0)]) (RO (hcO 2 f))))
    (mulO 4 (cstO 9 [(1,0)]) (addO (mulO 4 (cO ten) (RO (hcO 3 f))) (RO (RO (RO (hcO 3 f)))))))
    (mulO 4 (cstO 64 [(1,0)]) (addO (mulO 4 (cO [(20,0)]) (RO (hcO 4 f))) (RO (RO (RO (hcO 4 f))))))

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ}

theorem rep_three : Rep x J 4 (3 : Pressure.Poly) (cO [(3,0)]) := by
  have e : (3 : Pressure.Poly) = Pressure.axial (fun _ => (3 : ℝ)) := (map_ofNat MvPolynomial.C 3).symm
  rw [e]
  exact rep_axial fun l _ => by simp [val, mono_zero]

theorem rep_twenty : Rep x J 4 (20 : Pressure.Poly) (cO [(20,0)]) := by
  have e : (20 : Pressure.Poly) = Pressure.axial (fun _ => (20 : ℝ)) := (map_ofNat MvPolynomial.C 20).symm
  rw [e]
  exact rep_axial fun l _ => by simp [val, mono_zero]

theorem rep_mean4 {s : Pressure.Poly} {t : OTab} (hs : Rep x J 4 s t) :
    Rep x J 4 (Pressure.mean₄ s) (mean4 t) := by
  have h8 : Rep x J 4 (Pressure.scalar (1/8)) (cstO 8 [(1,0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  exact rep_mul h8 (rep_add (rep_add (rep_mul rep_three (rep_coeff hs (by decide)))
    (rep_coeff hs (by decide))) (rep_mul rep_three (rep_coeff hs (by decide))))

theorem rep_ang4 {s : Pressure.Poly} {t : OTab} (hs : Rep x J 4 s t) :
    Rep x J 4 (Pressure.angularInverse s) (ang4 t) := by
  have h4 : Rep x J 4 (Pressure.scalar (1/4)) (cstO 4 [(1,0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  have h9 : Rep x J 4 (Pressure.scalar (1/9)) (cstO 9 [(1,0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  have h64 : Rep x J 4 (Pressure.scalar (1/64)) (cstO 64 [(1,0)]) :=
    rep_axial fun l _ => by rw [val_one]; norm_num
  have r3 := rep_R (rep_hc (n' := 4) hs (m := 3) (by decide))
  have r4 := rep_R (rep_hc (n' := 4) hs (m := 4) le_rfl)
  exact rep_sub (rep_sub (rep_sub (rep_neg (rep_R (rep_hc hs (by decide))))
    (rep_mul h4 (rep_R (rep_hc hs (by decide)))))
    (rep_mul h9 (rep_add (rep_mul rep_ten r3) (rep_R (rep_R r3)))))
    (rep_mul h64 (rep_add (rep_mul rep_twenty r4) (rep_R (rep_R r4))))

end

end QS.Quartic.Ellipse
