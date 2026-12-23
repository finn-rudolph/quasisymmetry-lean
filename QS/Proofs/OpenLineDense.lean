module

public import QS.Proofs.OpenLineCurrent
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.Ring.Periodic

/-! # On a surface, a line that does not close is dense (step B6)

Let the current be tangent, and let `X` be a frame map onto a flux surface.
In its coordinates the flow of `Y` is the translation along the first
axis. The second coordinates of the periods of `X` form a subgroup of the
real line. If one horizontal line never returns, two widely separated
visits to one small chart give arbitrarily small nonzero elements of this
subgroup, so it is dense. Then every field line is dense in the surface.
-/

@[expose] public section

namespace QS.OpenLine

open Filter Set Topology SmoothFlow Analytic JointBoozer Metric
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {φ : ℝ × E3 → E3}
    {x : E3} {t : ℝ} {V : Set E3} {X : ℝ × ℝ → E3}

/-- Every trajectory in `S` is dense in `S`. -/
def DenseLines (φ : ℝ × E3 → E3) (S : Set E3) : Prop :=
  ∀ x ∈ S, S ⊆ closure (range fun r => φ (r,x))

/-- The current is tangent to the flux surfaces: `curl B · ∇s = 0` off the axis. -/
def TangentCurrent (U Γ : Set E3) (B : E3 → E3) (s : E3 → ℝ) : Prop :=
  ∀ x ∈ U \ Γ, inner ℝ (curl B x) (gradient s x) = 0

/-- If the current is tangent, there is a frame map onto each flux surface through any of its points. -/
theorem leaf_frame (h : IsNestedEquilibrium U Γ B p s) (hj : TangentCurrent U Γ B s)
    (hx : x ∈ leaf (U \ Γ) s t) :
    ∃ X, IsFrameMap (leaf (U \ Γ) s t) B s X ∧ X 0 = x ∧ range X = leaf (U \ Γ) s t := by
  have ht : t ∈ s '' (U \ Γ) := ⟨_, hx⟩
  have hc := h.label.compact _ ht
  have hF := frameHyp h
  have hex : ∀ y ∈ leaf (U \ Γ) s t, ∃ X, IsFrameMap (leaf (U \ Γ) s t) B s X ∧ X 0 = y :=
    fun _ hy => exists_frameMap hF (fun z hz => frame_comm hF
      (fun _ hw => h.equilibrium.solenoidal _ hw.1) hj hz) hc hy
  obtain ⟨X, hX, he⟩ := hex _ hx
  exact ⟨X, hX, he, range_frameMap hF hc (h.label.connected _ ht) hex hX⟩

/-- In the coordinates of a frame map the flow of `Y` is the translation along the first axis. -/
theorem frame_flow (hf : AnalyticFlow (Y B) U φ) (hV : V ⊆ U)
    (hX : IsFrameMap (leaf V s t) B s X) (u : ℝ × ℝ) (r : ℝ) :
    φ (r,X u) = X ((r,0) + u) := by
  refine hf.unique (hV (hX.mem u).1) (γ := fun r => X ((r,0) + u))
    (fun r => hV (hX.mem _).1) ?_ (by change X ((0 : ℝ × ℝ) + u) = X u; rw [zero_add]) r
  intro a
  have hd := ((hX.smooth.differentiable one_ne_zero) ((a,0)+u)).hasFDerivAt.comp_hasDerivAt a
    (((hasDerivAt_id' a).prodMk (hasDerivAt_const a (0 : ℝ))).add_const u)
  rw [hX.deriv] at hd
  rw [Y_eq_frame B s]
  exact hd

private def transverse (X : ℝ × ℝ → E3) : AddSubgroup ℝ where
  carrier := {u | ∃ v, Function.Periodic X (v,u)}
  zero_mem' := ⟨0, Function.periodic_with_period_zero X⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a+b, ha.add_period hb⟩
  neg_mem' := by
    rintro u ⟨a, ha⟩
    exact ⟨-a, ha.neg⟩

private theorem transverse_period (hF : FrameHyp V B s) (hc : IsCompact (leaf V s t))
    (hX : IsFrameMap (leaf V s t) B s X) {u v : ℝ × ℝ} (he : X u = X v) :
    u.2 - v.2 ∈ transverse X := by
  refine ⟨u.1 - v.1, ?_⟩
  change Function.Periodic X (u-v)
  intro w
  simpa only [sub_add_cancel, show w - v + u = w + (u - v) by abel] using
    hX.translate_eq hX hF hc he (w-v)

private theorem transverse_dense (hF : FrameHyp V B s) (hc : IsCompact (leaf V s t))
    (hX : IsFrameMap (leaf V s t) B s X) (hr : range X = leaf V s t)
    (hi : Function.Injective (fun r : ℝ => X (r,0))) : Dense (transverse X : Set ℝ) := by
  let γ (r : ℝ) := X (r,0)
  obtain ⟨y, hy, hcy⟩ := hc.exists_mapClusterPt (u := γ) (f := atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall fun _ => hX.mem _)))
  obtain ⟨u, rfl⟩ := (show y ∈ range X by rwa [hr])
  apply AddSubgroup.dense_of_not_isolated_zero
  intro ε hε
  let O := Ioo (u.1-1) (u.1+1) ×ˢ Ioo (u.2-ε/2) (u.2+ε/2)
  have ho : O ∈ 𝓝 u := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  obtain ⟨W, hw, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ((hX.local_chart hF u).2 O ho)
  obtain ⟨r,q,hrq,hr',hq'⟩ := two_visits hcy (show ∀ᶠ z in 𝓝 (X u), z ∈ W from hw)
  obtain ⟨a, ⟨ha, ha'⟩, ea⟩ := hsub ⟨hr', hX.mem (r,0)⟩
  obtain ⟨b, ⟨hb, hb'⟩, eb⟩ := hsub ⟨hq', hX.mem (q,0)⟩
  have hper (c : ℝ × ℝ) (d : ℝ) (e : X c = γ d) : c.2 ∈ transverse X := by
    simpa using transverse_period hF hc hX (u := c) (v := (d,0)) e
  have hn : a.2 ≠ b.2 := by
    intro he
    have e := hX.translate_eq hX hF hc (a := a) (b := (r,0)) ea (b-a)
    have hba : b-a + (r,0) = (b.1-a.1+r,0) := by ext <;> simp [he]
    rw [sub_add_cancel, hba, eb] at e
    have ht : q = b.1-a.1+r := hi e
    linarith [ha.1, hb.2]
  rcases hn.lt_or_gt with hlt | hlt
  · exact ⟨b.2-a.2, (transverse X).sub_mem (hper _ _ eb) (hper _ _ ea),
      sub_pos.mpr hlt, by linarith [ha'.1, hb'.2]⟩
  · exact ⟨a.2-b.2, (transverse X).sub_mem (hper _ _ ea) (hper _ _ eb),
      sub_pos.mpr hlt, by linarith [hb'.1, ha'.2]⟩

/-- Step B6. On a flux surface that contains a trajectory which never
returns, every trajectory is dense. -/
theorem dense_of_injective (h : IsNestedEquilibrium U Γ B p s)
    (hf : AnalyticFlow (Y B) U φ) (hj : TangentCurrent U Γ B s)
    (hx : x ∈ leaf (U \ Γ) s t) (hi : Function.Injective (fun r => φ (r,x))) :
    DenseLines φ (leaf (U \ Γ) s t) := by
  obtain ⟨X, hX, h0, hr⟩ := leaf_frame h hj hx
  have hflow := frame_flow hf sdiff_subset hX
  have hh : Function.Injective (fun r : ℝ => X (r,0)) := by
    intro u v huv
    apply hi
    simpa [← h0, hflow] using huv
  have hd := transverse_dense (frameHyp h) (h.label.compact t ⟨_, hx⟩) hX hr hh
  intro y hy z hz
  obtain ⟨u, rfl⟩ := (show y ∈ range X by rwa [hr])
  obtain ⟨v, rfl⟩ := (show z ∈ range X by rwa [hr])
  let f (r : ℝ) := X (v.1, r + u.2)
  have hc : Continuous f := hX.smooth.continuous.comp
    (continuous_const.prodMk (continuous_id.add continuous_const))
  have hm : f '' (transverse X : Set ℝ) ⊆ range (fun r => φ (r,X u)) := by
    rintro _ ⟨r, ⟨a, ha⟩, rfl⟩
    refine ⟨v.1-a-u.1, ?_⟩
    change φ (v.1-a-u.1,X u) = X (v.1, r + u.2)
    rw [hflow, ← ha ((v.1-a-u.1,0) + u)]
    congr 1
    ext <;> simp; ring
  have hmem := closure_mono hm (image_closure_subset_closure_image hc (mem_image_of_mem f (hd (v.2-u.2))))
  simpa [f] using hmem

end QS.OpenLine
