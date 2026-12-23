module

public import QS.Lib.ClockProfileApplication
public import QS.Lib.ClockSylvesterCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Two polynomial identities, one leading degree and one Bézout test
over the residue field suffice to exclude both exceptional values and
the entire remaining mixed profile. -/

@[expose] public section
namespace QS.ClockProfile.Kind
open Polynomial Sylvester

variable (s : Kind)

theorem prime_valid : s.prime.Prime := by cases s <;> norm_num [prime]

/-- The order map acts on D coefficients inside W coefficients. -/
noncomputable def residue (m : Minor) : (ZMod s.prime)[X][X] :=
  (s.minor m).map (mapRingHom s.reduce)

/-- Mathlib uses the shifted columns of the second input first.
Both sizes are fixed, including after any degree drop. -/
def SylvesterTest : Prop :=
  ∃ P Q : (ZMod s.prime)[X],
    (s.residue .f).resultant (s.residue .h) 25 25 = s.factor.map s.reduce * P ∧
    (s.residue .f).resultant (s.residue .k) 25 24 = s.factor.map s.reduce * Q ∧
    P.natDegree = 1248 ∧ IsCoprime P Q

variable {s}

theorem three_minors {R S K : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Field K]
    (a : Minor → R[X][X]) (b : R[X]) (ρ : R →+* S) (φ : R →+* K)
    (hφ : Function.Injective φ) (monic : b.Monic) (deg : b.natDegree = 2)
    (bounds : ∀ m : Minor, (a m).natDegree ≤ m.height ∧
      (∀ i, ((a m).coeff i).natDegree ≤ m.total - i) ∧ b ∣ (a m).coeff m.height)
    (D W : K) (zero : ∀ m : Minor, (a m).eval₂ (eval₂RingHom φ D) W = 0)
    (test : ∃ P Q : S[X],
      ((a .f).map (mapRingHom ρ)).resultant ((a .h).map (mapRingHom ρ)) 25 25 = b.map ρ * P ∧
      ((a .f).map (mapRingHom ρ)).resultant ((a .k).map (mapRingHom ρ)) 25 24 = b.map ρ * Q ∧
      P.natDegree = 1248 ∧ IsCoprime P Q) : False := by
  obtain ⟨f, ft, fb⟩ := bounds .f
  obtain ⟨h, ht, hb⟩ := bounds .h
  obtain ⟨k, kt, kb⟩ := bounds .k
  simp only [Minor.height, Minor.total] at f h k ft ht kt fb hb kb
  obtain ⟨P, eP, dP, zP⟩ := Sylvester.project (K := K) (N := 1248) _ _ _ deg (by decide : 1 < 25+25)
    f h fb hb (resultant_bound _ _ (by decide : 25 ≤ 37) (by decide : 25 ≤ 38) ft ht (by decide))
  obtain ⟨Q, eQ, _, zQ⟩ := Sylvester.project (K := K) (N := 1186) _ _ _ deg (by decide : 1 < 25+24)
    f k fb kb (resultant_bound _ _ (by decide : 25 ≤ 37) (by decide : 24 ≤ 36) ft kt (by decide))
  obtain ⟨p, q, ep, eq, dp, cop⟩ := test
  have rp := reduced_quotient ρ _ _ _ _ p monic eP ep
  have rq := reduced_quotient ρ _ _ _ _ q monic eQ eq
  exact Sylvester.lift φ hφ ρ P Q D dP (by decide) (by rwa [rp]) (by rwa [rp, rq])
    (zP _ W (zero .f) (zero .h)) (zQ _ W (zero .f) (zero .k))

theorem projection_of_sylvester (test : s.SylvesterTest) : s.Projection := by
  let : Fact s.prime.Prime := ⟨s.prime_valid⟩
  intro _ φ hφ monic deg bounds D W zero
  exact three_minors s.minor s.factor s.reduce φ hφ monic deg bounds D W zero test

end QS.ClockProfile.Kind
