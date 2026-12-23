module

public import QS.Proofs.CoreZeroEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative selection from the two scalar records. -/

@[expose] public section

namespace QS.CoreZero.Envelope

open Set Filter Topology

variable {a : Envelope} {C K N : ℝ} {i : Bool} {v : ℝ}

theorem arithmetic {r M E d j m : ℝ}
    (cr : 1 ≤ C) (nr : 1 ≤ N) (kk : K = 16 * C * N) (small : 16*K*C*r ≤ 1)
    (pr : 0 < r) (pm : 0 < M) (dm : 0 ≤ d)
    (score : M = j + K*d) (slope : d ≤ 2*r*C*M)
    (control : (M/(4*r) - E)/K ≤ C*M) (bound : m ≤ C*(M + |(M/(4*r) - E)/K|)) :
    0 < E ∧ 0 < j ∧ N*m < E ∧ N*d < j ∧ M ≤ 2*j ∧ M ≤ 8*r*E := by
  have cp := zero_lt_one.trans_le cr
  have np := zero_lt_one.trans_le nr
  have kp : 0 < K := by rw [kk]; positivity
  have nk : N ≤ K := by rw [kk]; nlinarith [mul_le_mul_of_nonneg_right cr np.le]
  have sm : 16*K*C*r*M ≤ M := by simpa using mul_le_mul_of_nonneg_right small pm.le
  have kd : K*d ≤ M/8 := by linarith [mul_le_mul_of_nonneg_left slope kp.le]
  have jp : 0 < j := by linarith
  have nd : N*d < j := by linarith [mul_le_mul_of_nonneg_right nk dm]
  have eq : M - 4*r*E ≤ 4*r*C*M*K := by
    have h := (div_le_iff₀ kp).mp control
    have t := (div_le_iff₀ (by positivity : 0 < 4*r)).mp (sub_le_iff_le_add.mp h)
    linarith
  have b : M ≤ 8*r*E := by linarith
  have ep : 0 < E := pos_of_mul_pos_right (pm.trans_le b) (by positivity)
  have p : M/(4*r) ≤ 2*E := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have z : 0 < M/(4*r) := by positivity
  have a : |(M/(4*r)-E)/K| ≤ E/K := by
    rw [abs_div, abs_of_pos kp]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) kp.le
  have w : 8*r*K ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left cr (by positivity : 0 ≤ 16*K*r)
    nlinarith
  have mk : M ≤ E/K := (le_div_iff₀ kp).mpr (by
    linarith [mul_le_mul_of_nonneg_right b kp.le, mul_le_mul_of_nonneg_right w ep.le])
  have bound' : m ≤ C * (E/K + E/K) :=
    bound.trans (mul_le_mul_of_nonneg_left (add_le_add mk a) cp.le)
  have h : m*K ≤ 2*C*E := by
    apply (le_div_iff₀ kp).mp
    exact bound'.trans_eq (by ring)
  have le : N*m < E := by
    apply lt_of_mul_lt_mul_left _ cp.le
    rw [kk] at h
    linarith [mul_pos cp ep]
  exact ⟨ep,jp,le,nd,by linarith,b⟩

/-- Ratios obtained with an absolute slope constant. -/
structure Chosen (a : Envelope) (N : ℝ) (i : Bool) (v : ℝ) : Prop where
  label : v ∈ a.labels
  active : 0 < a.j i v
  nonzero : 0 < a.e i v
  small : N * a.d i v < a.j i v
  steep : N * a.m i v < a.e i v
  compare : ∀ l, a.j l v ≤ 2 * a.j i v
  width : ∀ l, a.j l v ≤ 8 * a.r v * a.e i v

theorem Data.choose (h : a.Data C) (hn : 1 ≤ N)
    (shrunk : ∀ t ∈ a.labels, 16 * (16 * C * N) * C * a.r t ≤ 1) :
    ∃ i v, a.Chosen N i v := by
  let K := 16 * C * N
  have hk : 1 ≤ K := by
    have cr := h.large
    unfold K
    nlinarith [one_le_mul_of_one_le_of_one_le cr hn]
  obtain ⟨i,v,hv,pm,hm⟩ := h.second K hk
  have r : a.Record K i v := ⟨hv,pm,hm⟩
  obtain ⟨bd,ct⟩ := r.control h hk
  obtain ⟨ep,jp,le,nd,a1,a2⟩ := arithmetic h.large hn (K := K) rfl (shrunk v hv)
    (h.rad hv) pm (h.nn i v hv).2.1 (j := a.j i v) rfl
      (r.slope h hk) bd ct
  have q (l : Bool) : a.j l v ≤ a.score K i v :=
    ((le_add_of_nonneg_right (h.nn l v hv).2.1).trans (h.dom hk l hv)).trans
      (r.below h l hv le_rfl)
  exact ⟨i,v,hv,jp,ep,nd,le,fun l => (q l).trans a1,fun l => (q l).trans a2⟩

end QS.CoreZero.Envelope
