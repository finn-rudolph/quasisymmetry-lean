module

public import QS.Proofs.TransverseCenterGraph
public import QS.Proofs.AlgFastBranchModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Passage from the signed boundary prime of `TransverseKernelRigidity` to the graph used in
`ParticularAlgebraicity`. The smaller ring here needs neither a square root of K nor
inversion of an angular factor. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast QS.ParticularAlg.Fast.Branch

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {A : Type} [CommRing A] [Algebra ℂ A]

structure Chart (A : Type) [CommRing A] [Algebra ℂ A] where
  x : A
  t : A
  a : A
  b : A
  s : A
  y : A
  c : A
  l : A
  gen : Algebra.adjoin ℂ {x,t,a,b,s,y,c,l} = ⊤

namespace Chart

variable (w : Chart A) (D : Derivation ℂ A A)

structure Basic : Prop where
  dt : D w.t = w.b*(w.t^2-1)
  db : D w.b = w.s-(w.a-w.b*w.t)*w.b
  dy : D w.y = 2*(1-w.x-w.a)*w.y

structure Landing (P : Ideal A) : Prop where
  prime : P.IsPrime
  stable : ∀ a ∈ P, D a ∈ P
  x : w.x ∈ P
  c : w.c ∈ P
  l : w.l ∈ P
  moves : ∀ z : ℂ, w.t-algebraMap ℂ A z ∉ P
  unit : w.y*(1-w.t^2) ∉ P
  a : 4*w.a+w.y ∈ P
  s : 16*w.s-((4*w.y-32)*w.b-w.t*(w.y^2+16*w.y)) ∈ P
  conic : 16*(w.b-2*w.t)^2-((3*w.y^2+16*w.y+32)*w.t^2-2*(w.y+4)^2) ∈ P

structure Restriction (g : Graph K) where
  σ : A →ₐ[ℂ] g.R
  chain : ∀ a : Arc g, ∀ x, σ (-D x) = velocity g a.d (σ x)
  x : σ w.x = 0
  t : σ w.t = g.T
  y : σ w.y = g.Y
  c : σ w.c = 0
  a : 4*σ w.a = -g.Y
  b : σ w.b = g.B
  s : 16*σ w.s = (4*g.Y-32)*g.B-g.T*(g.Y^2+16*g.Y)

variable {w D} {g : Graph K}

theorem arc_rule (a : Arc g) (x : g.R) : (a.d x).val = g.D x.val := by
  have aux (v : K) (hv : v ∈ g.R) : (a.d ⟨v,hv⟩).val = g.D v := by
    change v ∈ Algebra.adjoin ℂ ({g.y,g.t,g.b} : Set K) at hv
    induction hv using Algebra.adjoin_induction with
    | mem v hv =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      rcases hv with rfl|rfl|rfl
      · change (a.d g.Y).val = _
        rw [a.site.dy,g.dy]; rfl
      · change (a.d g.T).val = _
        rw [a.site.dt,g.dt]; rfl
      change (a.d g.B).val = _
      rw [a.site.db,g.db]; rfl
    | algebraMap c =>
      change (a.d (algebraMap ℂ _ c)).val = _
      rw [a.d.map_algebraMap,g.D.map_algebraMap]; rfl
    | add x y hx hy ih jh =>
      change (a.d (⟨x,hx⟩+⟨y,hy⟩)).val = _
      rw [map_add,Subalgebra.coe_add,ih,jh,map_add]
    | mul x y hx hy ih jh =>
      change (a.d (⟨x,hx⟩*⟨y,hy⟩)).val = _
      rw [a.d.leibniz,smul_eq_mul,smul_eq_mul,Subalgebra.coe_add,Subalgebra.coe_mul,
        Subalgebra.coe_mul,ih,jh,g.D.leibniz,smul_eq_mul,smul_eq_mul]
  exact aux _ x.2

private theorem scale_mem {n : ℂ} {x : K} (hn : n ≠ 0) (h : n • x ∈ g.R) : x ∈ g.R := by
  simpa only [inv_smul_smul₀ hn] using g.R.smul_mem h n⁻¹

private theorem image {φ : A →ₐ[ℂ] K} (h : ImageCurve φ w.x w.t w.a w.b w.s w.y w.c)
    (hl : φ w.l = 0) (hy : φ w.y = g.y) (ht : φ w.t = g.t) (hb : φ w.b = g.b)
    (x : A) : φ x ∈ g.R := by
  have y : φ w.y ∈ g.R := hy.symm ▸ g.Y.2
  have t : φ w.t ∈ g.R := ht.symm ▸ g.T.2
  have b : φ w.b ∈ g.R := hb.symm ▸ g.B.2
  have hx : x ∈ Algebra.adjoin ℂ ({w.x,w.t,w.a,w.b,w.s,w.y,w.c,w.l} : Set A) := by
    rw [w.gen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem v hv =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h.x]; exact zero_mem _
    · exact t
    · apply scale_mem (by norm_num : (4:ℂ) ≠ 0)
      rw [Algebra.smul_def,map_ofNat,h.a]; exact neg_mem y
    · exact b
    · apply scale_mem (by norm_num : (16:ℂ) ≠ 0)
      rw [Algebra.smul_def,map_ofNat,h.s]
      exact sub_mem (mul_mem (sub_mem (mul_mem (ofNat_mem _ _) y) (ofNat_mem _ _)) b)
        (mul_mem t (add_mem (pow_mem y _) (mul_mem (ofNat_mem _ _) y)))
    · exact y
    · rw [h.c]; exact zero_mem _
    rw [hl]; exact zero_mem _
  | algebraMap c => rw [φ.commutes]; exact g.R.algebraMap_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | mul _ _ _ _ ih jh => rw [map_mul]; exact mul_mem ih jh

variable [IsDomain A]

theorem restrict {P : Ideal A} (f : w.Basic D) (p : w.Landing D P)
    (h : Two A) (hc : w.c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (g : Graph K), Nonempty (w.Restriction D g) := by
  obtain ⟨K,hK,aK,u,hu⟩ := Generic.exists_of_prime (D := D) p.prime p.stable
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have l := ImageCurve.of_vanishing u.σ w.x w.t w.a w.b w.s w.y w.c
    ((hu _).mpr p.x) ((hu _).mpr p.c) (fun z e => p.moves z ((hu _).mp e))
    (fun e => p.unit ((hu _).mp e)) ((hu _).mpr p.a) ((hu _).mpr p.s) ((hu _).mpr p.conic)
  let d : Derivation ℂ K K := (16:K) • u.fieldD
  have he (x : A) : d (u.σ x) = 16 * u.σ (D x) := by
    rw [show d = (16:K) • u.fieldD from rfl,smul_apply,smul_eq_mul,u.deriv]
  have dy : d (u.σ w.y) = 8*u.σ w.y*(u.σ w.y+4) := by
    rw [he,f.dy,map_mul,map_mul,map_ofNat,map_sub,map_sub,map_one,l.x]
    linear_combination -8*u.σ w.y*l.a
  have dt : d (u.σ w.t) = 16*u.σ w.b*(u.σ w.t^2-1) := by
    rw [he,f.dt,map_mul,map_sub,map_pow,map_one,mul_assoc]
  have db : d (u.σ w.b) =
      (8*u.σ w.y-32)*u.σ w.b+16*u.σ w.t*u.σ w.b^2-
      u.σ w.t*(u.σ w.y^2+16*u.σ w.y) := by
    rw [he,f.db,map_sub,map_mul,map_sub,map_mul]
    linear_combination l.s - 4*u.σ w.b*l.a
  have hy : u.σ w.y = -4 ∨ Transcendental ℂ (u.σ w.y+4) := by
    apply or_iff_not_imp_left.mpr
    intro hn h'
    obtain ⟨z,hz⟩ := complex_of_algebraic h'
    have hh := congrArg d hz.symm
    rw [map_add,dy,show d 4 = 0 from d.map_natCast 4,add_zero,d.map_algebraMap] at hh
    exact hn (add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (by norm_num) l.y)))
  let G : Graph K := ⟨u.degree h hc l.c l.moves,d,u.σ w.y,u.σ w.t,u.σ w.b,
    l.moves,hy,l.conic,dy,dt,db⟩
  let σ : A →ₐ[ℂ] G.R := u.σ.codRestrict G.R (image (g := G) l ((hu _).mpr p.l) rfl rfl rfl)
  refine ⟨K,hK,aK,G,⟨⟨σ,?_,Subtype.ext l.x,rfl,rfl,Subtype.ext l.c,
    Subtype.ext l.a,rfl,Subtype.ext l.s⟩⟩⟩
  intro a x
  apply Subtype.ext
  change u.σ (-D x) = (-1/16:ℂ) • (a.d (σ x)).val
  rw [map_neg,arc_rule]
  change -u.σ (D x) = (-1/16:ℂ) • d (u.σ x)
  rw [he,Algebra.smul_def,map_div₀,map_neg,map_one,map_ofNat]
  field_simp

end Chart

end

end QS.RankTransverse.V.Fast.Angle
