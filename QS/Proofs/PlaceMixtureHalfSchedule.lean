module

public import QS.Proofs.PlaceMixtureHalfLower

/-! Order of substitution in the half-speed test. The Riccati coefficient
at z⁴ and the Q coefficient at z⁶ are retained as equations. The
corresponding slots 29 and 38 are solved using M₄ and M₆ respectively
(indices here in z = 1/k). -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries.Partner

open Cert LiftJet.Line.Taylor.Bounded

noncomputable section

def column (i : ℕ) : List (ℕ × Kind) :=
  (if i = 4 then [] else [(4*i+13,Kind.ric i)]) ++
  (if i = 6 then [] else [(4*i+14,Kind.q i)]) ++ [(4*i+15,Kind.c i)]

def schedule (b : Partner) :=
  let d := if b = .fast then 10 else 8
  let outer := (List.range d).flatMap (fun i => column (i+1))
  let late : List (ℕ × Kind) :=
    [(4,if b = .fast then .m 2 else .first),(29,.m 4),(38,.m 6),
      (3,if b = .fast then .ric 4 else .second)]
  outer ++ late

def finish : Partner → List Kind
  | .fast => [.q 6,.m 8,.m 10]
  | _ => [.m 2,.ric 4,.q 6,.m 8]

def allRows (b : Partner) := b.schedule.map Prod.snd ++ b.finish

def test (b : Partner) (target : List CPoly) :=
  b.allRows.all b.validate && run (b.schedule.map Prod.fst) (b.allRows.map b.lower) target

theorem Given.test_zero {b : Partner} {e : ℕ → ℂ} {j t L : ℂ} {s : Series}
    {p : PressureProfiles} {target : List CPoly} (h : b.Given p e j t L s)
    (ht : b.test target = true) : Zero (b.env e j t L s) target := by
  rw [test,Bool.and_eq_true] at ht
  exact sound h.nn ht.2 (h.all_zero ht.1)

end
end QS.PressurePlace.Pole.HalfSeries.Partner
