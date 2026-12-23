module

public import QS.Proofs.AlgLargeTiltRead
public import QS.Proofs.AlgLargeTiltBoundary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The projective point of the moving y-axis at y=1, ℓ=0.
The exact norm kills the first-order reciprocal tilt c. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w x : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w}

structure Point {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w : A}
    (f : Flat p E h w) (χ : A →ₐ[ℂ] ℂ) extends Probe (p.normal w) χ E where
  y : χ p.y = 1
  l : χ p.l = 0

namespace Point

theorem exists_point [Algebra.FiniteType ℂ A] [IsDomain A]
    {K : Type} [Field K] [Algebra ℂ K] {φ : A →ₐ[ℂ] PowerSeries K} {j : ℂ}
    (r : Second p 0 φ j) (gen : Generates p) (cn : p.c ≠ 0) (f : Flat p E h w) :
    ∃ χ : A →ₐ[ℂ] ℂ, Nonempty (Point f χ) := by
  obtain ⟨χ,hχ,hy⟩ := r.specialize gen 1
  obtain ⟨u,v,a,b,s⟩ := r.line
  simp only [Frame.map,map_zero,zero_mul] at u v a b s
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have az := (mul_eq_zero.mp a).resolve_left (by norm_num)
  rw [az,mul_zero] at b
  rw [az,mul_zero,zero_mul] at s
  have hw : χ w = 0 := by
    have hz : χ p.u = 0 := hχ u
    have hv : χ p.v = 0 := hχ v
    have ha : χ p.a = 0 := hχ az
    have hb : χ p.b = 0 := hχ b
    have hs : χ p.s = 0 := hχ s
    have hc : χ p.c = 0 := hχ r.c
    have hl : χ p.l = 0 := hχ r.l
    have e' : p.off w ≤ p.cut := by
      rw [Frame.off]
      exact sup_le (Ideal.mul_le_left.trans (Ideal.span_mono (by simp [Frame.cut])))
        (Ideal.mul_le_left.trans (Ideal.span_mono (by simp [Frame.cut])))
    have z := kill χ hc hl (e' f.row.1)
    simp only [Frame.tilt,Frame.kick,Frame.pressure,map_add,map_sub,map_mul,map_pow,map_neg,
      map_zero,map_ofNat,hz,hv,ha,hb,hs,hc,hl,hy,zero_mul,mul_zero] at z
    linear_combination -z/12
  have cent : p.normal w ≤ RingHom.ker χ := by
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hχ u
    · exact hχ v
    · exact hχ az
    · exact hχ b
    · exact hχ s
    · exact hχ r.c
    exact hw
  obtain ⟨pt⟩ := Initial.exists_dir (p.nc w) cn χ
  exact ⟨χ,⟨⟨⟨pt,cent,f.stable⟩,hy,hχ r.l⟩⟩⟩

variable (q : Point f χ)

theorem first_prod {x y : A} (hx : x ∈ p.normal w) (hy : y ∈ p.normal w) :
    q.q 2 (x*y) = q.q 1 x*q.q 1 y :=
  q.mul (i := 1) (j := 1) (by rwa [pow_one]) (by rwa [pow_one])

theorem c : q.q 1 p.c = 0 := by
  have hg := add_mem (mul2 (p.nu w) (p.nu w)) (mul2 (p.nv w) (p.nv w))
  rw [← pow_two,← pow_two] at hg
  apply sq_eq_zero_iff.mp
  rw [pow_two,← q.first_prod (p.nc w) (p.nc w),← pow_two,f.norm,
    q.scalar hg,map_mul,q.l,zero_mul,zero_mul]

theorem side (hx : x ∈ p.side w) : q.q 1 x = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have hb' : ∃ t ∈ p.normal w, p.l*t = b := by
    change b ∈ Ideal.span {p.l} • p.normal w at hb
    refine Submodule.smul_induction_on hb ?_ ?_
    · intro r hr s hs
      obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨u*s,Ideal.mul_mem_left _ _ hs,by rw [smul_eq_mul,mul_assoc]⟩
    rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u+v,add_mem hu hv,by rw [mul_add]⟩
  obtain ⟨t,ht,rfl⟩ := hb'
  rw [map_add,q.scalar (i := 1) (by rw [pow_one]; exact p.nc w),q.c,mul_zero,
    q.scalar (i := 1) (by rwa [pow_one]),q.l,zero_mul,add_zero]

theorem rest {n : ℕ} (hx : x ∈ p.rest w n) : q.q (n+1) x = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,q.vanish hb,add_zero,add_comm n 1]
  change a ∈ p.side w • p.normal w^n at ha
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro r hr s hs
    rw [smul_eq_mul,q.mul (i := 1) (j := n) (by rw [pow_one]; exact p.side_le w hr) hs,
      q.side hr,zero_mul]
  intro a b ha hb; rw [map_add,ha,hb,zero_add]

theorem quiet {n : ℕ} (hx : x ∈ p.rest w n) : q.toProbe.Waves (n+1) x 0 :=
  .silent (p.rest_le w n hx) (q.killed (f.rest n) (fun _ => q.rest) hx)

theorem one {k : ℕ} (hx : x ∈ p.normal w)
    (e : E x-(k:ℂ) • x ∈ p.rest w 0) :
    q.toProbe.Waves 1 x (Polynomial.C (q.q 1 x)*Polynomial.X^k) :=
  .atom (by rwa [pow_one]) k _ (.of_rate rfl (q.killed (f.rest 0) (fun _ => q.rest) e))

end Point
end
end QS.LargeTilt
