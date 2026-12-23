module

public import QS.Lib.ClockRationalProjectionJets
public import QS.Lib.ClockRationalProjectionNormalize
public import QS.Data.ClockRationalProjectionWindows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Common algebra of the two ends. All changes of variables are
fraction-free rewrites of the actual coefficient. The final checks
test equality, so failure to replace a term never proves its vanishing. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection

open ActiveClock Packed Curve

noncomputable section


structure Profiles (e : End) : Prop where
  B : e.j*e.P.b11 = -3*(e.g-e.t)/2
  Δ : e.P.b02-e.P.b20 = -1/2-3*e.g-e.j*e.P.b11
  Cg : 6*(e.P.c30-e.j*e.P.c21-e.P.c12) = 58*e.g^2+8*e.g+1
  Ct : 6*(e.P.c30+e.j*e.P.c21-e.P.c12) = 58*e.t^2+8*e.t+1
  b : 2*e.P.b02 = e.D-3*(e.g+e.t)/2-e.P.pp

variable {e : End}

theorem Profiles.axes_hold (h : Profiles e) : ∀ r ∈ axes, Rule.Holds r (base e.vars) := by
  intro r hr
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    intro _
    simp (disch := decide +kernel) only [prod,ratio1,ratio2,sm,minus,Packed.sq,s1,d1,s2,
      val_collect,val_times,val_plus,val_neg,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,List.sum_cons,List.sum_nil,fun i => var (base e.vars) i rfl,
      fun i => num (base e.vars) i rfl]
    norm_num [base,End.vars,A₁,A₂]
  · rw [e.fourth]; ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination -2*h.b + 4*h.Δ - 4*h.B
  · linear_combination 2*e.j*h.B - 2*e.P.b11*e.sq
  · linear_combination -2*h.b
  · linear_combination -(h.Cg+h.Ct)/2
  · linear_combination e.j*(h.Ct-h.Cg)/2 - 6*e.P.c21*e.sq

theorem Profiles.common_hold (h : Profiles e) : ∀ r ∈ common, Rule.Holds r (base e.vars) := by
  have hs : Rule.Holds spin (base e.vars) := by
    intro _
    simp only [spin,num _ _ rfl]
    norm_num [base,End.vars,← pow_two,e.sq]
  intro r hr
  simp only [common,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hr
  rcases hr with hr | rfl
  · exact h.axes_hold _ hr
  · exact hs


def regular (x : ℕ → ℂ) (p : Packed) := Gives x p 0

theorem Profiles.norm_zero (h : Profiles e) {rs : List Rule} {p : Packed}
    (hs : ∀ r ∈ rs, Rule.Holds r (base e.vars)) (hp : val (base e.vars) p = 0) :
    regular (base e.vars) (norm rs p) := by
  have hg : Gives (base e.vars) p 0 := fun _ => hp
  have H := ((num _ (6^30)).mul hg).rewriteAll (rs := common ++ rs)
    (fun r hr => (List.mem_append.mp hr).elim (h.common_hold r) (hs r))
  rw [mul_zero] at H
  exact H

open Cert

structure Lead (x : ℕ → ℂ) : Prop where
  q2 : eval x Tables.Q2 = 0
  q3 : eval x Tables.Q3 = 0
  c2 : eval x Tables.C2 = 0
  c3 : eval x Tables.C3 = 0

structure Last (x : ℕ → ℂ) : Prop extends Lead x where
  q4 : eval x Tables.Q4 = 0
  m2 : eval x Tables.M2 = 0
  m3 : eval x Tables.M3 = 0
  m4 : eval x Tables.M4 = 0

structure FirstChecks : Prop where
  qo : (Q 5).ok = true
  co : C.ok = true
  q2 : check (norm [] (takePower 2 (Q 5))) (raw Tables.Q2) = true
  q3 : check (norm [] (takePower 3 (Q 5))) (raw Tables.Q3) = true
  c2 : check (norm [] (takePower 2 C)) (raw Tables.C2) = true
  c3 : check (norm [] (takePower 3 C)) (raw Tables.C3) = true

structure LastChecks : Prop extends FirstChecks where
  mo : M.ok = true
  q4 : check (norm [] (takePower 4 (Q 5))) (raw Tables.Q4) = true
  m2 : check (norm [] (takePower 2 M)) (raw Tables.M2) = true
  m3 : check (norm [] (takePower 3 M)) (raw Tables.M3) = true
  m4 : check (norm [] (takePower 4 M)) (raw Tables.M4) = true

theorem Profiles.compare (h : Profiles e) {p : Packed} {q : CPoly}
    (hp : val (base e.vars) p = 0) (hc : check (norm [] p) (raw q) = true) :
    eval (base e.vars) q = 0 :=
  (Gives.checked (h.norm_zero (rs := []) (by simp) hp)
    (show Gives (base e.vars) (raw q) (eval (base e.vars) q) from fun _ => rfl) hc).symm

theorem Profiles.lead (h : Profiles e) (t : FirstChecks)
    (eq : Equations e.P e.speed e.J) : Lead (base e.vars) :=
  ⟨h.compare (e.project eq.q t.qo (by decide : 2 < 5)) t.q2,
   h.compare (e.project eq.q t.qo (by decide : 3 < 5)) t.q3,
   h.compare (e.project eq.c t.co (by decide : 2 < 4)) t.c2,
   h.compare (e.project eq.c t.co (by decide : 3 < 4)) t.c3⟩

theorem Profiles.last (h : Profiles e) (t : LastChecks)
    (eq : Equations e.P e.speed e.J) : Last (base e.vars) :=
  ⟨h.lead t.toFirstChecks eq,
   h.compare (e.project eq.q t.qo (by decide : 4 < 5)) t.q4,
   h.compare (e.project eq.m t.mo (by decide : 2 < 5)) t.m2,
   h.compare (e.project eq.m t.mo (by decide : 3 < 5)) t.m3,
   h.compare (e.project eq.m t.mo (by decide : 4 < 5)) t.m4⟩

end
end QS.ClockCurve.Rational.Projection
