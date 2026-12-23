module

public import QS.Proofs.PlaceMixtureJCheck
import Mathlib.Tactic.LinearCombination

/-! The three scalar pullbacks for the spin test. All three are over ℂ. The four target
polynomials in each case are the starting rows of the corresponding elimination in
`QS.Data.PlaceMixtureEnd0`, `QS.Data.PlaceMixtureEnd1` or `QS.Data.PlaceMixtureEnd2`. Case0
and Case1 use Q₂,Q₁,Q₀ and the augmented determinant of C₅,C₄,M₈. Case2 needs only
Q₃,Q₂,Q₁,Q₀. -/

public section

namespace QS.PressurePlace.LiftJet.Spin.Pull

open Cert Rows Face SpinEnd

variable {e : ℕ → ℂ} {g a V M : ℂ}

theorem guards {g V : ℂ} (hg : g*(4*V-1) = 2*V-1) (hn : g ≠ 0) :
    4*V-1 ≠ 0 ∧ 2*V-1 ≠ 0 := by
  have hd : 4*V-1 ≠ 0 := by
    intro he
    rw [he,mul_zero] at hg
    have : (1:ℂ) = 0 := by linear_combination 2*hg+he
    exact one_ne_zero this
  exact ⟨hd,hg ▸ mul_ne_zero hn hd⟩

theorem generic_q (hp : Parameters e (-1) g a V M) (h : FullTail e (-1) g a V)
    (hg : g*(4*V-1) = 2*V-1) (hq : sample e (-1) V a M rowQ) :
    let u := SpinEnd.point V M (e 35*e 2)
    eval u Case0.p0 = 0 ∧ eval u Case0.p1 = 0 ∧ eval u Case0.p2 = 0 :=
  Branch.Qsound (b := .main) (gen := true) hp ⟨h,hg⟩ hq
    ⟨hp.nv,hp.nm,hp.v1,fun _ => guards hg hp.ng⟩ Branch.qMain

theorem generic_det (hp : Parameters e (-1) g a V M) (h : FullTail e (-1) g a V)
    (hg : g*(4*V-1) = 2*V-1) (hc : sample e (-1) V a M rowC)
    (hm : sample e (-1) V a M cleanM) :
    eval (SpinEnd.point V M (e 35*e 2)) Case0.p3 = 0 :=
  Branch.detSound (b := .main) (gen := true) hp ⟨h,hg⟩ hc hm
    ⟨hp.nv,hp.nm,hp.v1,fun _ => guards hg hp.ng⟩ Branch.detMain

theorem exceptional_q (hp : Parameters e (-1) (-1/2) a V M) (h : FullTail e (-1) (-1/2) a V)
    (hq : sample e (-1) V a M rowQ) :
    let u := SpinEnd.point V M (e 35*e 2)
    eval u Case1.p0 = 0 ∧ eval u Case1.p1 = 0 ∧ eval u Case1.p2 = 0 :=
  Branch.Qsound (b := .exceptional) (gen := false) hp ⟨h,rfl⟩ hq
    ⟨hp.nv,hp.nm,hp.v1,by simp⟩ Branch.qExc

theorem exceptional_det (hp : Parameters e (-1) (-1/2) a V M)
    (h : FullTail e (-1) (-1/2) a V)
    (hc : sample e (-1) V a M rowC) (hm : sample e (-1) V a M cleanM) :
    eval (SpinEnd.point V M (e 35*e 2)) Case1.p3 = 0 :=
  Branch.detSound (b := .exceptional) (gen := false) hp ⟨h,rfl⟩ hc hm
    ⟨hp.nv,hp.nm,hp.v1,by simp⟩ Branch.detExc

theorem slow_q (hp : Parameters e (-2/3) (-1) a V M) (h : SlowTail e (-2/3) (-1) a V)
    (hq : sample e (-2/3) V a M rowQ) :
    SpinEnd.Rows Case2.p0 Case2.p1 Case2.p2 Case2.p3 V M (coef e) :=
  Branch.slowSound (b := .slow) hp h hq Branch.qSlow

end QS.PressurePlace.LiftJet.Spin.Pull
