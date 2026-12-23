module

public import QS.Proofs.CoreZeroData
import QS.Proofs.CoreZeroAngular
import QS.Proofs.CoreZeroTransverse
import QS.Proofs.CoreZeroStationary
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Application of the two crossings to the samples. No particular
choice of the low-order amplitude corrections enters the obstruction. -/

public section

namespace QS.CoreZero.Trial

open Filter Asymptotics Scale
open scoped ContDiff

variable {r : Trial} {s d A g : Scalar}

theorem Law.transverse_estimate (h : r.Law) (hp : r.Principal s d A) (he : r.ErrorBounds s) :
    (r.y r.N + (fun _ : ℕ => Complex.I) * r.z) =O[atTop] s := by
  have ha := hp.small.trans hp.bounded
  have ha2 := left ha ha
  have hu (u) (h : r.transverse u) : r.U u =O[atTop] (r.a * r.a) :=
    (he.value u h).trans (left ha2 (Scale.refl _))
  refine IsBigO.trans (transverse_crossing ha hp.nonzero (hp.y _ (Or.inl rfl))
    (hp.y _ (Or.inr rfl)) (hp.value _ (Or.inl rfl)) hp.leading (hp.value _ (Or.inr rfl))
    hp.direction hp.curl (hu _ (Or.inl rfl)) (hu _ (Or.inr rfl)) he.curl ?_) hp.small
  funext j
  have e := (h.eq j).closed.self_of_nhds (r.N j) (r.L j)
  rw [h.normalized j, mul_one] at e
  exact e

theorem Law.amplitude_deriv (h : r.Law) (hp : r.Principal s d A) (he : r.ErrorBounds s) :
    (r.a * r.a * r.diff r.χ) =O[atTop] (1 : Scalar) := by
  have eq : r.a * r.a * r.diff r.χ = r.F r.L + r.U r.L := by
    funext j
    have e := (h.eq j).eq.self_of_nhds (r.L j)
    rw [h.normalized j, mul_one] at e
    exact e
  rw [eq]
  have ha := hp.small.trans hp.bounded
  have ha2 := left ha ha
  exact Scale.add (hp.value _ (Or.inr rfl)) ((he.value _ (Or.inr rfl)).trans (left ha2 ha2))

theorem Law.angular_estimate (h : r.Law) (hp : r.Principal s d A) (he : r.ErrorBounds s)
    (hs : s =O[atTop] g) (hg : g =O[atTop] (1 : Scalar))
    (hn : r.y r.N =O[atTop] g) (hl : r.z =O[atTop] g)
    (u : ℕ → E3) (hu : r.transverse u) :
    (r.coeff A * r.y u) =O[atTop] (r.a * s) ∧
      (r.coeff A * r.m u + A * (r.z * r.y u)) =O[atTop] (s * g) := by
  have da (j : ℕ) := ((h.eq j).shear.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have sa : Sample r.x r.L (fun _ => r.α) r.a r.z :=
    Sample.of_diff (fun j => (h.eq j).shear.differentiableAt (by simp))
  have sc : Sample r.x r.L r.χ 1 (r.diff r.χ) :=
    ⟨h.normalized, fun j => (h.eq j).smooth.differentiableAt (by simp), fun _ => rfl⟩
  have sy : Sample r.x r.L (fun j p => fderiv ℝ r.α p (u j)) (r.y u) (r.m u) :=
    Sample.of_diff (fun j => (da j).clm_apply (differentiableAt_const _))
  have st : Sample r.x r.L (fun _ p => fderiv ℝ r.α p (r.K p)) r.T r.T' :=
    Sample.of_diff (fun j => (da j).clm_apply (h.generator j))
  have ho := fun j => (h.eq j).principal
  have hr := fun j => (h.eq j).remainder
  have eq := sampled_crossing (K := r.K) (u := u) h.eq sa sc sy st
    (Sample.of_diff (slot_diff ho u)) (Sample.of_diff (flowSlot_diff ho h.generator))
    (Sample.of_diff (curlSlot_diff ho h.generator u)) (Sample.of_diff (slot_diff hr u))
    (Sample.of_diff (flowSlot_diff hr h.generator)) (Sample.of_diff (curlSlot_diff hr h.generator u))
  have hY : r.y u =O[atTop] g := by rcases hu with rfl | rfl <;> assumption
  exact angular_crossing hp.small hp.nonzero hs hg hl hY (hp.m u hu)
    (h.amplitude_deriv hp he) hp.angular_shear hp.angular_shear_first
    (hp.value u hu) (hp.first u hu) hp.angular hp.angular_first hp.angular_deriv
    (hp.mixed u hu) (hp.mixed_first g hs hn hl u hu)
    (he.value u hu) (he.first u hu) he.angular he.angular_first
    (he.mixed u hu) (he.mixed_first u hu) eq.1 eq.2

/-- Apply the angular estimate on both fixed slots and combine them in
the (N − iL) direction. -/
theorem Law.obstruction (h : r.Law) (hp : r.Principal s d A) (he : r.ErrorBounds s)
    (hy : ∀ᶠ j in atTop, r.minus j ≠ 0) (hs : s =o[atTop] r.minus)
    (hm : r.y r.N =O[atTop] r.minus → r.z =O[atTop] r.minus →
      (d * r.mixed) =O[atTop] (s * r.minus)) : False := by
  have hc := h.transverse_estimate hp he
  obtain ⟨hn, hl⟩ := transverse_slots hc hs.isBigO
  have hb : r.minus =O[atTop] (1 : Scalar) :=
    Scale.sub (hp.y _ (Or.inl rfl)) (imag (hp.y _ (Or.inr rfl)))
  have est := h.angular_estimate hp he hs.isBigO hb hn hl
  obtain ⟨n₁, n₂⟩ := est r.N (Or.inl rfl)
  obtain ⟨l₁, l₂⟩ := est r.L (Or.inr rfl)
  refine stationary_false (a := r.a) (z := r.z) (c := r.coeff A) hy hs ?_ hp.unit ?_ ?_ ?_ (hm hn hl)
  · convert hc using 1
    unfold minus
    ring
  · convert double hp.angular_value using 1
    unfold coeff
    ring
  · convert Scale.sub n₁ (imag l₁) using 1
    unfold minus z
    ring
  · convert Scale.sub n₂ (imag l₂) using 1
    unfold mixed minus z
    ring

end QS.CoreZero.Trial
