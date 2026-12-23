module

public import QS.Proofs.TransverseInvPath
public import QS.Proofs.TransverseInvTiltLift
public import QS.Proofs.TransverseInvBranches
public import QS.Proofs.TransverseInvSmall
public import QS.Proofs.TransverseInvTerminal
public import QS.Proofs.TransverseInvDecay
public import QS.Proofs.TransverseEndSlowFinal
public import QS.Proofs.TransverseEndLinear
public import QS.Proofs.TransverseEndBounded
public import QS.Proofs.TransverseEndFastLocal
public import QS.Proofs.TransverseEndLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Remaining local computations on the algebraic curve. The profiles use the same indexing as the
disk equations, so 3 c₃₀ = H₂₂ and d = 2-e. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable [CharZero LField] {z : Jet LField} {J u : LField} {o : LField → ℚ} {θ σ : ℚ}

/-- Finite nonzero curvature. -/
theorem Path.unit_test (h : Path z) (p : PlaceData z o J u θ σ) (hk : o z.K = 0) :
    OrdGe o z.X 0 ∧ OrdGe o z.p 0 ∧ OrdGe o z.T 0 := by
  rcases p.unit_cases h.Q hk with good|⟨x,a,i,w⟩|⟨t,x,r⟩
  · exact good
  · exact (p.small_absurd h.Q h.C hk a x w).elim
  · exact (Resonant.absurd ⟨p,hk,t,x,r⟩ h.Q h.C h.M h.N).elim

/-- Tests at a zero of K, allowing the d = 2 small residue. -/
theorem Path.zero_bounds (h : Path z) (p : PlaceData z o J u θ σ) (hk : 0 < o z.K) :
    OrdGe o z.G 0 ∧
    ((θ ≤ o z.K ∧ ∃ I, I^2 = -1 ∧ OrdGe o (z.K*z.X-I) (o z.K)) ∨
      (z.c.e = 0 ∧ ∃ q : ℚ, 0 < q ∧ OrdGe o z.G q)) := by
  exact p.zeroLimit h.toCorrect hk

theorem Path.zero_test (h : Path z) (p : PlaceData z o J u θ σ) (hk : 0 < o z.K) :
    OrdGe o z.G 0 ∧ (AtZero z o ∨
      (z.c.e = 0 ∧ ∃ q : ℚ, 0 < q ∧ OrdGe o z.G q)) := by
  obtain ⟨a,b⟩ := h.zero_bounds p hk
  exact ⟨a,b.imp_left (fun ⟨t,_,i,x⟩ => p.at_zero hk t i x)⟩

/-- The bounded case uses the raw rows `h.system.row42` and `h.system.row40`. -/
theorem Path.bounded_decay (h : Path z) (p : PlaceData z o J u θ σ) (hk : o z.K < 0)
    (b : Bounded z o) :
    OrdGe o z.X (-o z.K/2) ∧ OrdGe o (z.p-z.X) (-o z.K/2) := by
  exact p.boundedLimit h.toCorrect hk b.1 b.2

theorem Path.bounded_test (h : Path z) (p : PlaceData z o J u θ σ) (hk : o z.K < 0)
    (b : Bounded z o) : z.c.higher 2 2 = z.c.e / 4 ∧ OrdGe o z.T 0 ∧
    OrdGe o z.X (-o z.K/2) ∧ OrdGe o (z.p-z.X) (-o z.K/2) := by
  obtain ⟨x,l⟩ := h.bounded_decay p hk b
  exact ⟨p.decay h.C hk x l,p.bounded_spin hk x l,x,l⟩

/-- Fast case. Bounded tilt with unbounded relative speed. -/
theorem Path.fast_test (h : Path z) (p : PlaceData z o J u θ σ) (hk : o z.K < 0)
    (x : OrdGe o z.X 0) (l : ¬ OrdGe o (z.p-z.X) 0) :
    (z.c.e = 2 ∨ z.c.e = 23/8) ∧ OrdGe o z.T 0 ∧ θ = -o z.K/2 ∧ Higher o z.X 0 := by
  exact p.fastLocal h.toCorrect hk x l

/-- Linear case. Unbounded tilt. Includes the exclusion of the mixed profile. -/
theorem Path.linear_test (h : Path z) (p : PlaceData z o J u θ σ) (hk : o z.K < 0)
    (x : ¬ OrdGe o z.X 0) : ∃ y : ℝ, LinearEnd z o y := by
  exact p.linearLimit h.toCorrect hk x

theorem Path.unbounded_test (h : Path z) (p : PlaceData z o J u θ σ) (hk : o z.K < 0)
    (b : ¬ Bounded z o) : Fast z o ∨ ∃ y : ℝ, LinearEnd z o y := by
  by_cases x : OrdGe o z.X 0
  · obtain ⟨e,t,a,y⟩ := h.fast_test p hk x (fun l => b ⟨x,l⟩)
    exact Or.inl ⟨e,t,p.fast_tilt hk a y t,OrdGe.of_eq (by rw [p.speed_order hk.ne,a]; ring)⟩
  exact Or.inr (h.linear_test p hk x)

/-- Linear lift. For each of the two profiles the lift in powers of
1/v is needed through order four. The coefficient of v in K(T-t)
is U₂/y. The coefficient of the second-order N test is also required. -/
theorem Path.lift_test (h : Path z) (m : Moving z) {y : ℝ} (a : AllLinear z y) :
    ∃ w : Lift,
      ((y = -1/9 ∧ y*w.a = -z.c.j/3 ∧ (z.c.I+w.t)*(379*z.c.I+131*w.t) = 0) ∨
       (y = 5/583 ∧ y*w.a = 1821*z.c.j/(3*3203) ∧
        (z.c.I+w.t)*(973973*z.c.I+9943617*w.t) = 0)) ∧
      ∀ (o : LField → ℚ), Over o → o z.K < 0 → ∀ v, Oriented z o y v →
        Three o v (w.spin z) w.a w.b w.c ∧ Three o v (lag z) w.d w.e w.f := by
  exact h.lifted m a

theorem Path.common (h : Path z) (m : Moving z) {y : ℝ} (a : AllLinear z y) :
    ∃ w, Common w z y := by
  obtain ⟨w,p,e⟩ := h.lift_test m a
  refine ⟨{w with x := y*w.d/2},?_,?_,?_⟩
  · intro q
    change w.a = 0 at q
    rcases p with ⟨_,b,_⟩|⟨_,b,_⟩ <;> rw [q,mul_zero] at b <;> linarith
  · exact p.imp (fun ⟨i,_,b⟩ => ⟨i,b⟩) (fun ⟨i,_,b⟩ => ⟨i,b⟩)
  · intro o ho hk
    obtain ⟨v,r⟩ := h.oriented ho hk (a o ho hk)
    obtain ⟨t,l⟩ := e o ho hk v r
    let i := algebraMap ℂ LField Complex.I
    have hi : i^2 = -1 := by dsimp [i]; rw [← map_pow,Complex.I_sq,map_neg,map_one]
    obtain ⟨u,θ,σ,p⟩ := h.at_end hi ho hk.ne
    have x := h.tilt_lift (w := w) p (a o ho hk) r t.1 l.1
    rw [r.root] at x
    exact ⟨v,r.pole,r.nz,r.root,x,t,l⟩

end

end QS.RankTransverse.V
