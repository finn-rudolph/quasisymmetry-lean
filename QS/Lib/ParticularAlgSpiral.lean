module

public import QS.Lib.ParticularAlgSeparation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.EndPoint

noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] (D : Derivation ℂ R R)

variable {P T Z H A B L N w : R}

/-- U is the scaled squared curvature. S vanishes by separation.
J/U can play the role of i even in a fibre with both signs. -/
theorem polar_mode (hm : IsUnit H) (dh : D H = 0) (dz : D Z = -2*Z)
    (hg : P^2+T^2 = H-Z)
    (hj : 2*D (D (J D P T)) + 11*D (J D P T) + 14*J D P T = 0)
    (hs : D (U D P T) = -2*U D P T →
        2*D (D (S D P T)) + 13*D (S D P T) + 21*S D P T = 0) :
    U D P T = Z ∧ J D P T ^ 2 = -Z^2 := by
  have hu : U D P T = Z := by
    have ht := congrArg D hg
    simp only [pow_two, map_add, D.leibniz, smul_eq_mul, map_sub, dh,dz] at ht
    apply (natUnit R 2).mul_left_cancel
    unfold U
    linear_combination ht
  have he : S D P T*(H-Z) = Z^2 + J D P T^2 := by
    rw [← hg, ← hu]
    unfold S U J
    ring
  have hh := null_speed D hm dh dz hj (hs (by rw [hu,dz])) he
  rw [hh,zero_mul] at he
  exact ⟨hu,by linear_combination -he⟩

theorem stationary (hw : w^2 = -1) : D w = 0 := by
  have ht := congrArg D hw
  rw [pow_two, D.leibniz, smul_eq_mul, map_neg, D.map_one_eq_zero] at ht
  have hu : IsUnit w := IsUnit.of_mul_eq_one (-w) (by rw [mul_neg, ← pow_two,hw,neg_neg])
  apply ((natUnit R 2).mul hu).mul_left_cancel
  linear_combination ht

theorem line_identity (hw : w^2 = -1) (hu : U D P T = Z) (hj : J D P T = Z*w)
    (he : A*D P+B*D T = 4*N*Z*B) :
    (P^2+T^2)*Z*(A+w*B-4*N*B*(P+w*T)) = 0 := by
  unfold U at hu
  unfold J at hj
  linear_combination (P+w*T)*(P^2+T^2)*he - (P+w*T)*(A*P+B*T)*hu -
    (P+w*T)*(B*P-A*T)*hj + Z*(A*T^2-B*P*T)*hw

theorem spiral (hg : IsUnit (P^2+T^2)) (hz : IsUnit Z) (dz : D Z = -2*Z) (da : D A = 0) (db : D B = 0)
    (dn : D N = 0) (hl : L = A*P+B*T+2*N*Z*B) (hw : w^2 = -1)
    (he : L = N*w) (hu : U D P T = Z) (hj : J D P T = Z*w) :
    A+w*B = 4*N*B*(P+w*T) := by
  have h := congrArg D (hl.symm.trans he)
  simp only [map_add, D.leibniz, smul_eq_mul, Dnum D 2, da, db, dn, dz, stationary D hw] at h
  have ht : A*D P+B*D T = 4*N*Z*B := by linear_combination h
  exact sub_eq_zero.mp ((hg.mul hz).mul_left_cancel ((line_identity D hw hu hj ht).trans (mul_zero _).symm))

end

end QS.ParticularAlg.EndPoint
