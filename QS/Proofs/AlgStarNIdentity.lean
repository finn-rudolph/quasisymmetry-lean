module

public import QS.Proofs.AlgStarNBand
import Mathlib.Tactic.Ring

/-! Compare the two normalizations of the N row by a single
integer polynomial identity on the six field variables. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Normalization

open ActiveClock Packed Cert
open NRow (euler jet)

noncomputable section

def signRule : Rule := ⟨1,[8,8],const (-1)⟩
def denomRule : Rule := ⟨192,[9],const 1⟩

section Profiles

open Symbols.Form
open Symbols.Form renaming v → sym

def dRule : Rule :=
  ⟨1,[37],pack (sub (add (sub (num 2) (scale 4 (sym 25))) (scale 2 (sym 27))) (sym 6))⟩

def hRule : Rule :=
  let d := sym 6
  let B := sub (sym 25) (sym 27)
  ⟨16,[7],pack (add (add (scale 48 (mul (sym 11) (sym 32)))
    (add (scale 13 d.sq) (sub (scale 72 (mul d B)) (scale 53 d))))
    (add (sub (scale 288 B.sq) (scale 144 B))
      (add (scale 144 (sub (sub (sym 30) (sym 28)) (sym 26).sq)) (num 58))))⟩

end Profiles

/-- Clear w = 1/192 in the half jets. Reduce j² to −1 and
replace slot 37 by the solution of the profile equation for d.
The target uses the equation for 16h, which is linear in h. -/
def sourceRules :=
  List.replicate 7 denomRule ++ List.replicate 3 signRule ++ List.replicate 2 dRule

def reduceSource :=
  (times (const (4*192^7)) source).rewriteAll sourceRules

def target : Packed := ⟨nForm.poly,nForm.safe⟩

def reduceTarget := (times (const (3*192^7)) target).rewriteBy hRule

/-- The complete finite comparison. The inputs are the two bands
of NRow.formula and the shared nForm in QS.Data.AlgStarInputs. -/
theorem direct : check reduceSource reduceTarget = true := by decide +kernel

variable {K : Type} [Field K]

private theorem target_support :
    nForm.poly.all (fun a => Nat.blt a.2 (256^8)) = true := by decide +kernel

theorem target_gives (p : Input K) (j w : PowerSeries K) (f : ℕ → PowerSeries K) :
    Gives (point p j w f) target p.residual := by
  intro ho
  change eval (point p j w f) nForm.poly = nForm.val
    (args p.x p.t p.a p.b p.s p.y (PowerSeries.C p.d) (PowerSeries.C p.h))
  rw [← PressurePlace.Formula.eval_poly _ (e := nForm) ho]
  suffices ∀ P : CPoly, P.all (fun a => Nat.blt a.2 (256^8)) = true →
      eval (point p j w f) P = eval
        (args p.x p.t p.a p.b p.s p.y (PowerSeries.C p.d) (PowerSeries.C p.h)) P from
    this _ target_support
  intro P hP
  unfold eval
  congr 1
  apply List.map_congr_left
  intro b hb
  have hm : b.2 < 256^8 := Nat.blt_eq.mp (List.all_eq_true.mp hP _ hb)
  rw [RowLift.mono_eq_prod_lt _ hm,RowLift.mono_eq_prod_lt _ hm]
  congr 1

variable {A : Type} [CommRing A] {z : ℕ → A}

private theorem sign_holds (h : z 8 ^ 2 = -1) : signRule.Holds z := by
  simp only [Rule.Holds,signRule,Int.cast_one,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,one_mul,← pow_two,h]
  simpa using num z (-1)

private theorem denom_holds (h : 192*z 9 = 1) : denomRule.Holds z := by
  simp only [Rule.Holds,denomRule,Int.cast_ofNat,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,h]
  simpa using num z 1

private theorem pack_eq (z : ℕ → A) (q : Symbols.Form) {a : A} (h : q.value z = a) :
    Gives z (pack q) a := fun ho => (q.sound z ho).trans h

private theorem d_holds (h : z 6 = 2-4*z 25+2*z 27-z 37) : dRule.Holds z := by
  apply pack_eq
  simp only [dRule,Symbols.Form.value,Symbols.Form.scale,Int.cast_ofNat,Int.cast_one,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,h]
  ring

private theorem h_holds (h : 16*z 7 = 48*z 11*z 32 + 13*z 6^2 +
    72*z 6*(z 25-z 27) - 53*z 6 + 288*(z 25-z 27)^2 - 144*(z 25-z 27) -
    144*z 26^2 - 144*z 28 + 144*z 30 + 58) : hRule.Holds z := by
  apply pack_eq
  simp only [hRule,Symbols.Form.value,Symbols.Form.scale,Symbols.Form.sq,Int.cast_ofNat,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,h]
  ring

/-- Interpret the kernel comparison direct on the actual
series. Multiply by 192⁷ to clear the seven weights of half jets.
Only a scalar will need cancellation. -/
theorem weighted (p : Input K) (j w : PowerSeries K) (f : ℕ → PowerSeries K)
    (hj : j^2 = -1) (hw : 192*w = 1) (hf : p.Flow)
    (hd : PowerSeries.C p.d = 2-4*f 25+2*f 27-f 37)
    (hh : 16*PowerSeries.C p.h = 48*f 3*f 32 + 13*PowerSeries.C p.d^2 +
      72*PowerSeries.C p.d*(f 25-f 27) - 53*PowerSeries.C p.d + 288*(f 25-f 27)^2 -
      144*(f 25-f 27) - 144*f 26^2 - 144*f 28 + 144*f 30 + 58) :
    4*192^7*NRow.formula 0 0 p.y p.x p.t j (96*w) f
        (jet euler p.L (p.a-p.b)) (jet euler p.L (p.a+p.b)) =
      3*192^7*p.residual := by
  let z := point p j w f
  have hr : ∀ r ∈ sourceRules,
      Rule.Holds r z := by
    intro r hr
    simp only [sourceRules,List.mem_append,List.mem_replicate] at hr
    rcases hr with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩
    · exact denom_holds hw
    · exact sign_holds hj
    · exact d_holds hd
  have le := ((num z (4*192^7)).mul (source_gives hf hw)).rewriteAll hr
  have ri := ((num z (3*192^7)).mul (target_gives p j w f)).rewriteBy (h_holds (z := z) hh)
  have he := le.checked ri direct
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  exact he

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Normalization
