module

public import QS.Proofs.DiskRowsJets
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Recover a binary homogeneous part from ordinary derivatives on signed diameters.
The chain rule and Euler's formula give the same recurrence, including the factorial. -/

namespace QS.DiskRows

open Pressure RankDisk Filter Topology Real
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

open BoozerDisk (radialJet)

def ray (θ t : ℝ) : ℝ × ℝ := (t*cos θ,t*sin θ)

theorem ray_diff {F : Field} {P : Poly} {n : ℕ} (h : Fit d (n+1) P F) (l θ : ℝ) :
    deriv (fun t => F (l,ray θ t)) =ᶠ[𝓝 0] fun t =>
      cos θ * partialAlong (1,0) F (l,ray θ t) + sin θ * partialAlong (0,1) F (l,ray θ t) := by
  have h0 : ray θ 0 ∈ d.disk := by simpa [ray] using h.sl.center l
  have hc : Continuous (ray θ) := by unfold ray; fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((h.sl.isOpen l).mem_nhds h0)] with t ht
  have hr : HasDerivAt (ray θ) (cos θ,sin θ) t := by
    unfold ray
    simpa using ((hasDerivAt_id t).mul_const (cos θ)).prodMk
      ((hasDerivAt_id t).mul_const (sin θ))
  have hs := ((h.sm l).differentiableOn (by simp) _ ht).differentiableAt
    ((h.sl.isOpen l).mem_nhds ht)
  refine (hs.hasFDerivAt.comp_hasDerivAt t hr).deriv.trans ?_
  rw [show (cos θ,sin θ) = cos θ • ((1:ℝ),(0:ℝ)) + sin θ • ((0:ℝ),(1:ℝ)) by ext <;> simp,
    map_add,map_smul,map_smul]; rfl

theorem radial_step {F : Field} {P : Poly} {n : ℕ} (h : Fit d (n+1) P F) (l θ : ℝ) :
    ((n:ℝ)+1) * radialJet F (n+1) l θ = cos θ * radialJet (partialAlong (1,0) F) n l θ +
      sin θ * radialJet (partialAlong (0,1) F) n l θ := by
  have hs : ∀ {G : Field} {Q : Poly}, Fit d n Q G → ∀ a : ℝ,
      ContDiffAt ℝ n (fun t => a * G (l,ray θ t)) 0 := by
    intro G Q hg a
    have h0 : ray θ 0 ∈ d.disk := by simpa [ray] using h.sl.center l
    have hc : ContDiff ℝ ∞ (ray θ) := by unfold ray; fun_prop
    exact contDiffAt_const.mul ((((hg.sm l).contDiffAt
      ((h.sl.isOpen l).mem_nhds h0)).of_le (by simp)).comp 0 (hc.of_le (by simp)).contDiffAt)
  have hr := ((ray_diff h l θ).iteratedDeriv n).eq_of_nhds
  rw [iteratedDeriv_fun_add (hs h.ux _) (hs h.vy _),iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field] at hr
  simp only [radialJet,iteratedDeriv_succ',Nat.factorial_succ]
  unfold ray at hr
  rw [hr]; push_cast
  have div_step (a b : ℝ) :
      ((n:ℝ)+1) * ((cos θ*a + sin θ*b) / (((n:ℝ)+1)*(n.factorial:ℝ))) =
        cos θ * (a / (n.factorial:ℝ)) + sin θ * (b / (n.factorial:ℝ)) := by
    field_simp
  exact div_step _ _

def ev (l r θ : ℝ) : Poly →+* ℝ :=
  (MvPolynomial.eval ![r*cos θ,r*sin θ]).comp (evalAt l)

theorem ev_u (l r θ : ℝ) : ev l r θ u = r*cos θ := by
  simp [ev,evalAt_u]

theorem ev_v (l r θ : ℝ) : ev l r θ v = r*sin θ := by
  simp [ev,evalAt_v]

theorem ev_axial (l r θ : ℝ) (f : ℝ → ℝ) : ev l r θ (axial f) = f l := by
  simp [ev,evalAt_axial]

theorem ev_scalar (l r θ a : ℝ) : ev l r θ (scalar a) = a := ev_axial _ _ _ _

theorem ev_ext {P Q : Poly} (h : ∀ l r θ : ℝ, ev l r θ P = ev l r θ Q) : P = Q := by
  refine poly_ext fun i j => ?_
  funext l
  have he : evalAt l P = evalAt l Q := by
    refine MvPolynomial.funext fun x => ?_
    let z : ℂ := ⟨x 0,x 1⟩
    have hx : ![‖z‖ * cos z.arg,‖z‖ * sin z.arg] = x := by
      rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
      funext a; fin_cases a <;> rfl
    rw [← hx]; exact h l ‖z‖ z.arg
  rw [← rcf_evalAt,← rcf_evalAt,he]

theorem part_zero (P : Poly) : degreePart P 0 = axial (coeff P 0 0) := by
  apply poly_ext
  intro i j
  rw [cf_degreePart,cf_axial]
  split_ifs with h
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rfl
  all_goals first | omega | rfl

theorem part_euler (P : Poly) (n : ℕ) :
    scalar ((n:ℝ)+1) * degreePart P (n+1) =
      u * degreePart (du P) n + v * degreePart (dv P) n := by
  rw [← Nat.cast_succ,← degreePart_euler,RankDisk.euler,degreePart_add]
  apply poly_ext
  intro i j
  rw [cf_add,cf_add,cf_degreePart,cf_degreePart]
  cases i <;> cases j <;>
    simp only [cf_u_mul_zero,cf_u_mul_succ,cf_v_mul_zero,cf_v_mul_succ,cf_degreePart]
  all_goals split_ifs <;> first | omega | rfl

theorem ev_part {F : Field} {P : Poly} {n : ℕ} (h : Fit d n P F) (l r θ : ℝ) :
    ev l r θ (degreePart P n) = r^n * radialJet F n l θ := by
  induction n generalizing P F with
  | zero =>
    rw [part_zero,ev_axial,h.toMatches 0 0 (by decide)]
    simp [jet_eval_zero,radialJet]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    have he := congrArg (ev l r θ) (part_euler P n)
    rw [map_mul,ev_scalar,map_add,map_mul,map_mul,ev_u,ev_v,ih h.ux,ih h.vy] at he
    rw [he,pow_succ]
    linear_combination -(r^n*r) * radial_step h l θ

end

end QS.DiskRows

/-! From the radial expansion of `RadialTransport` to the full Cartesian jet of H.
No assumption on the sign of n or on the presence of individual modes is needed. -/

namespace QS.DiskRows

open Pressure RankDisk Real
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

theorem ev_harmonic (l r θ : ℝ) (m : ℕ) :
    ev l r θ (harmonic m).1 = r^m * cos (m*θ) ∧
    ev l r θ (harmonic m).2 = r^m * sin (m*θ) := by
  induction m with
  | zero => simp [harmonic]
  | succ m h =>
    simp only [harmonic,map_add,map_sub,map_mul,h.1,h.2,ev_u,ev_v,Nat.cast_succ,add_mul,one_mul,
      sin_add,cos_add,pow_succ]
    constructor <;> ring

theorem ev_q (l r θ : ℝ) : ev l r θ q = r^2 := by
  rw [q,map_add,map_pow,map_pow,ev_u,ev_v]
  linear_combination r^2 * sin_sq_add_cos_sq θ

theorem ev_transported (hs : d.HasRadialSplit c) (j : ℕ) (l r θ : ℝ) :
    ev l r θ (transported c j) = r^j * BoozerDisk.radialJet d.H j l θ := by
  rw [hs.expansion,transported,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := Finset.mem_Icc.mp hm
  split_ifs with hp
  · rw [map_mul,map_pow,ev_q,map_add,map_mul,map_mul,ev_axial,ev_axial,
      (ev_harmonic _ _ _ m).1,(ev_harmonic _ _ _ m).2,← pow_mul]
    have hpow : r^(2*((j-m)/2)) * r^m = r^j := by rw [← pow_add,show 2*((j-m)/2)+m=j by omega]
    rw [← hpow]
    ring
  · have hh := hs.family.support j m (by simp [TransportPairs.slot,hp]) l (Set.mem_univ _)
    rw [map_zero,hh.1,hh.2]; ring

theorem transport_part (hd : IsBoozerDisk U B p d) (hs : d.HasRadialSplit c)
    {j : ℕ} (hj : j ≤ 4) : degreePart (jetPoly d.H 4) j = transported c j := by
  have hsm := hs.homogeneous.smooth
  rw [← DiskRadial.domain_eq d] at hsm
  apply ev_ext
  intro l r θ
  rw [ev_part ((Fit.jetPoly_fit hd hsm 4).of_le hj),ev_transported hs]

theorem fit_transport (hd : IsBoozerDisk U B p d) (hs : d.HasRadialSplit c) :
    Fit d 4 (∑ j ∈ Finset.Icc 1 4, transported c j) d.H := by
  have hsm := hs.homogeneous.smooth
  rw [← DiskRadial.domain_eq] at hsm
  refine (Fit.jetPoly_fit hd hsm 4).replace ?_
  have hsum : (∑ j ∈ Finset.Icc 1 4, transported c j) = through (jetPoly d.H 4) 4 := by
    rw [through,Finset.sum_range_succ',transport_part hd hs (by decide : 0 ≤ 4)]
    have h0 : transported c 0 = 0 := by simp [transported]
    rw [h0,add_zero]
    norm_num [slots4,Finset.sum_range_succ,transport_part hd hs (by decide : 1 ≤ 4),
      transport_part hd hs (by decide : 2 ≤ 4),transport_part hd hs (by decide : 3 ≤ 4),
      transport_part hd hs (by decide : 4 ≤ 4)]
    ring
  rw [hsum]
  exact swap (through_sub _ _)

end

end QS.DiskRows
