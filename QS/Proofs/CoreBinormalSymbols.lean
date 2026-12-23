module

public import QS.Proofs.CoreBinormalScan
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Passing to principal parts in a normalized limit. A jet of degree n is bounded
in that degree and vanishes in degrees below n. -/

public section

namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x : E3} {W : Set E3} {f g : E3 → ℝ} {n : ℕ} {X Y : E3 → E3}

theorem order_ds (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiffOn ℝ ∞ Y W)
    (hf : IsLinOrder W n X Y f) (l : List E3) :
    IsLinOrder W (n + l.length) X Y (ds l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    have hd := IsLinOrder.sum Finset.univ (fun i y => v i * pd i (ds l f) y)
      (fun i _ => (ih.pd hW hX hY i).const_mul (v i))
    exact hd.congr fun y _ => (fderiv_eq_sum_pd (ds l f) y v).symm

namespace Scan
variable {P : Scan x}

theorem order_zero (hx : x ∈ W) (hW : IsOpen W) (hf : IsLinOrder W n X Y f)
    (hn : P.Reads (jetNorm n X Y) 0) : P.Reads f 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hx)
  obtain ⟨C, hC⟩ := hf.bound (isCompact_closedBall x r) hball
  apply hn.of_le (C := C)
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  rw [abs_of_nonneg (jetNorm_nonneg _)]
  exact hC y hy

theorem order_ds_zero (hx : x ∈ W) (hW : IsOpen W)
    (hX : ContDiffOn ℝ ∞ X W) (hY : ContDiffOn ℝ ∞ Y W) (hf : IsLinOrder W n X Y f)
    {m : ℕ} (hn : P.Reads (jetNorm m X Y) 0) {l : List E3} (hl : n + l.length ≤ m) :
    P.Reads (ds l f) 0 :=
  order_zero hx hW ((order_ds hW hX hY hf l).mono hl) hn

/-- Leading term of a product when the lower derivatives of the second factor vanish. -/
theorem ds_mul (hx : x ∈ W) (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (hf : ContDiffOn ℝ ∞ f W) (l : List E3)
    (hlo : ∀ k : List E3, k.length < l.length → P.Reads (ds k f) 0)
    {a : ℝ} (ha : P.Reads (ds l f) a) :
    P.Reads (ds l (fun y => g y * f y)) (g x * a) := by
  induction l using List.reverseRecOn generalizing f g a with
  | nil => exact Reads.mul ha (hg.continuousOn.continuousAt (hW.mem_nhds hx))
  | append_singleton l v ih =>
    have llt : l.length < (l ++ [v]).length := by simp
    have hg' : ContDiffOn ℝ ∞ (dd v g) W := smooth_ds_on hW hg [v]
    have hf' : ContDiffOn ℝ ∞ (dd v f) W := smooth_ds_on hW hf [v]
    have h1 := ih hg' hf (fun k hk => hlo k (hk.trans llt)) (hlo l llt)
    rw [mul_zero] at h1
    rw [ds_append] at ha ⊢
    have h2 := ih hg hf' (fun k hk => by
      have hh := hlo (k ++ [v]) (by simpa using hk)
      rw [ds_append] at hh
      exact hh) ha
    have he : ds [v] (fun y => g y * f y) =ᶠ[𝓝 x] fun y => dd v g y * f y + g y * dd v f y := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact dd_mul (differentiableAt_of_contDiffOn hW hg hy)
        (differentiableAt_of_contDiffOn hW hf hy) v
    have h := h1.add h2
    rw [zero_add] at h
    exact h.congr ((ds_congr he l).trans (ds_add hW hx (hg'.mul hf) (hg.mul hf') l)).symm

theorem ds_sum_reads {ι : Type*} (hx : x ∈ W) (hW : IsOpen W) (l : List E3)
    (F : ι → E3 → ℝ) (s : Finset ι) (A : ι → ℝ)
    (hs : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) W)
    (h : ∀ i ∈ s, P.Reads (ds l (F i)) (A i)) :
    P.Reads (ds l (fun y => ∑ i ∈ s, F i y)) (∑ i ∈ s, A i) :=
  (reads_sum s (fun i => ds l (F i)) A h).congr (ds_sum s F hW hx hs l).symm

/-- Cartesian derivatives suffice for boundedness in arbitrary constant directions. -/
theorem bounded_ds (hx : x ∈ W) (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (l : List E3)
    (h : ∀ k : List (Fin 3), k.length = l.length → P.Bounded (pds k f)) :
    P.Bounded (ds l f) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => exact h [] rfl
  | append_singleton l v ih =>
    have hi (i : Fin 3) : ContDiffOn ℝ ∞ (pd i f) W := contDiffOn_pd hW hf i
    have hb (i : Fin 3) : P.Bounded (ds l (pd i f)) := by
      refine ih (hi i) fun k hk => ?_
      have he : pds (k ++ [i]) f = pds k (pd i f) := by
        rw [← ds_pds, List.map_append, ds_append, ds_pds]; rfl
      rw [← he]
      exact h _ (by simp [hk])
    have e : dd v f = fun y => ∑ i : Fin 3, v i * pd i f y :=
      funext fun y => fderiv_eq_sum_pd f y v
    have mulc (i : Fin 3) :
        ds l (fun y => v i * pd i f y) =ᶠ[𝓝 x] fun y => v i * ds l (pd i f) y := by
      clear ih hb h
      induction l with
      | nil => exact .rfl
      | cons w l ih' =>
        refine (ds_congr ih' [w]).trans ?_
        filter_upwards [hW.mem_nhds hx] with y hy
        have hd := differentiableAt_of_contDiffOn hW (smooth_ds_on hW (hi i) l) hy
        simp only [ds, dd, fderiv_const_mul hd, smul_apply, smul_eq_mul]
    rw [ds_append, show ds [v] f = dd v f from rfl, e]
    exact (ds_sum_reads hx hW l (fun i y => v i * pd i f y) Finset.univ
      (fun i => v i * P.val (ds l (pd i f)))
      (fun i _ => contDiffOn_const.mul (hi i))
      (fun i _ => (Reads.scale (hb i) _).congr (mulc i).symm)).bd

/-- Normalized homogeneous degree n of f. -/
structure Jet (P : Scan x) (W : Set E3) (n : ℕ) (f : E3 → ℝ) : Prop where
  mem : x ∈ W
  op : IsOpen W
  smooth : ContDiffOn ℝ ∞ f W
  lower : ∀ l : List E3, l.length < n → P.Reads (ds l f) 0
  top : ∀ l : List E3, l.length = n → P.Bounded (ds l f)

/-- Value of the limiting derivative on constant vectors. -/
@[expose] noncomputable def sym (P : Scan x) (f : E3 → ℝ) (l : List E3) := P.val (ds l f)

namespace Jet

theorem read (h : P.Jet W n f) (l : List E3) (hl : l.length = n) :
    P.Reads (ds l f) (P.sym f l) := h.top l hl

theorem perm (h : P.Jet W n f) {l k : List E3} (hp : l.Perm k) :
    P.sym f l = P.sym f k := by
  have he := ds_perm h.op h.mem h.smooth hp
  have hev : (fun z : E3 × ℝ => z.2 * ds l f z.1) =ᶠ[(P.u : Filter (E3 × ℝ))]
      (fun z => z.2 * ds k f z.1) := by
    filter_upwards [P.near.eventually he] with z hz
    exact congrArg (z.2 * ·) hz
  unfold sym val limUnder
  rw [Filter.map_congr hev]

theorem dd_jet (h : P.Jet W (n + 1) f) (v : E3) : P.Jet W n (dd v f) := by
  refine ⟨h.mem, h.op, smooth_ds_on h.op h.smooth [v], ?_, ?_⟩
  · intro l hl
    have hh := h.lower (l ++ [v]) (by simpa using hl)
    rw [ds_append] at hh
    exact hh
  · intro l hl
    have hh := h.top (l ++ [v]) (by simp [hl])
    rw [ds_append] at hh
    exact hh

theorem mul (h : P.Jet W n f) (hg : ContDiffOn ℝ ∞ g W) (l : List E3) (hl : l.length = n) :
    P.Reads (ds l (fun y => g y * f y)) (g x * P.sym f l) :=
  ds_mul h.mem h.op hg h.smooth l (hl.symm ▸ h.lower) (h.read l hl)

theorem expand (h : P.Jet W n f) (v : E3) {l : List E3} (hl : l.length + 1 = n) :
    P.sym f (v :: l) = ∑ i : Fin 3, v i * P.sym f (unitVec i :: l) := by
  have hh := reads_sum Finset.univ (fun i y => v i * ds (unitVec i :: l) f y)
    (fun i => v i * P.sym f (unitVec i :: l))
    (fun i _ => (h.read (unitVec i :: l) hl).scale (v i))
  exact ((hh.congr (g := ds (v :: l) f)
    (.of_forall fun y => (fderiv_eq_sum_pd (ds l f) y v).symm)).eq)

end Jet
end Scan
end QS.CoreBinormal
