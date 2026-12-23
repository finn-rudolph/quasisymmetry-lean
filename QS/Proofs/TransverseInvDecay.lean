module

public import QS.Data.TransverseInvWeights
public import QS.Proofs.TransverseInvDrift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a bounded end the decay estimates on X and p-X already force the profile equality needed to
separate the linear ends. Extract the coefficient of K in C by evaluating at K = 1 and K = 0. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

def capC {R : Type*} [CommRing R] (d : Params R) (f : Frame R) :=
  weightC1 {d with K := 1} f - weightC1 {d with K := 0} f

theorem map_capC {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : Params R) (f : Frame R) :
    φ (capC d f) = capC (d.map φ) (f.map φ) := by
  rw [capC,map_sub,map_weightC1,map_weightC1]
  simp only [capC,Params.map,map_zero,map_one]

variable {F : Type*} [Field F] [CharZero F]

set_option maxHeartbeats 3500000 in -- extract the linear part in K
theorem separate_C (d : Params F) (f : Frame F) :
    weightC1 d f = weightC1 {d with K := 0} f + d.K*capC d f := by
  simp only [capC,weightC1]
  ring

set_option maxHeartbeats 2500000 in -- C evaluated at the decaying profile
theorem capC_limit {d : Params F} {f : Frame F} (e : f.E = 1) (x : f.Z = 0)
    (p : ∀ i, f.P i = 0) (t : ∀ i, f.T (i+1) = 0) (a : capC d f = 0) :
    4*d.H22 = d.e := by
  norm_num [capC,weightC1,
    x,e,p,t 0,t 1,t 2] at a
  linear_combination a / 3

variable [Algebra ℝ F] {z : Jet F} {o : F → ℚ} {J u : F} {θ σ : ℚ}

theorem Rates.leading_C (h : Rates z) (hc : z.C = 0) :
    z.r*weightC1 {z.params with K := 0} (z.weighted 1 1) +
      capC {z.params with K := 0} (z.weighted 1 1) = 0 := by
  have q := z.weightC1_eq 1
  rw [separate_C,hc,mul_zero] at q
  change z.r*weightC1 _ _ + capC z.params (z.weighted 1 1) = 0
  change weightC1 _ _ + z.K*capC _ _ = 0 at q
  linear_combination z.r*q - capC z.params (z.weighted 1 1)*h.unit

theorem PlaceData.regular_iter (p : PlaceData z o J u θ σ) (ht : θ < 0)
    {x : F} (hx : x ∈ z.curve J) (b : OrdGe o x 0) (i : ℕ) :
    z.D^[i] x ∈ p.over.W ∧ Higher o (z.D^[i+1] x) 0 := by
  have c (j : ℕ) := (p.jet_lead hx b j).2.1
  have a : 0 ≤ (i:ℚ) := Nat.cast_nonneg _
  have d : 0 < ((i+1:ℕ):ℚ) := by positivity
  exact ⟨p.over.integral <| (c i).mono (by nlinarith),⟨_,by nlinarith,c (i+1)⟩⟩

theorem PlaceData.decay (p : PlaceData z o J u θ σ) (hc : z.C = 0)
    (hk : o z.K < 0) (x : OrdGe o z.X (-o z.K/2))
    (l : OrdGe o (z.p-z.X) (-o z.K/2)) : z.c.higher 2 2 = z.c.e/4 := by
  let v := p.over
  letI : CharZero (ResidueField v.W) := v.char
  have q := l.resolve_left p.speed.1
  rw [p.speed_order hk.ne] at q
  have b : θ < 0 := by linarith
  have w : Higher o z.X 0 := ⟨_,by linarith,x⟩
  have y : Higher o z.p 0 := by
    rw [← sub_add_cancel z.p z.X]
    exact ⟨_,by linarith,v.ge_add l x⟩
  have r : Higher o z.r 0 := ⟨-o z.K,by linarith,OrdGe.of_eq (v.recip p.flow.toRates)⟩
  have hp (i : ℕ) := p.regular_iter b p.p y.ge i
  have ht (i : ℕ) := p.regular_iter b p.T (p.bounded_spin hk x l) i
  let c : ℝ →+* v.W := (algebraMap ℝ F).codRestrict v.W.toSubring (fun x => v.integral (v.ge x))
  let d : Params v.W :=
    ⟨0,⟨_,v.integral r.ge⟩,c z.c.I, c z.c.P, c z.c.e, c z.c.j, c z.c.P₁, c z.c.A₁,
      c (z.c.higher 4 0), c (z.c.higher 3 1), c (z.c.higher 2 2), c (z.c.higher 1 3),
      c (z.c.higher 0 4), c (z.c.higher 5 0), c (z.c.higher 4 1), c (z.c.higher 3 2),
      c (z.c.higher 2 3), c (z.c.higher 1 4), c (z.c.higher 0 5)⟩
  let f : Frame v.W := ⟨1,0,⟨_,v.integral w.ge⟩,0,0,fun i => ⟨_,(hp i).1⟩,fun _ => 0,fun i => ⟨_,(ht i).1⟩⟩
  have he : f.map v.W.subtype = z.weighted 1 1 := by
    simp only [Frame.map,Jet.weighted,f,map_one,map_zero,one_pow,one_mul]
    rfl
  have a : d.r*weightC1 d f + capC d f = 0 := by
    apply v.W.subtype_injective
    rw [map_add,map_mul,map_weightC1,map_capC,he,map_zero]
    exact p.flow.toRates.leading_C hc
  have t := congrArg (residue v.W) a
  rw [map_add,map_mul,show residue v.W d.r = 0 from v.red_pos r,zero_mul,zero_add,
    map_capC,map_zero] at t
  have pp : ∀ i, (f.map (residue v.W)).P i = 0 := by
    intro i
    change residue v.W (f.P i) = 0
    cases i with
    | zero => exact v.red_pos y
    | succ i => exact v.red_pos (hp i).2
  have tt : ∀ i, (f.map (residue v.W)).T (i+1) = 0 := fun i => v.red_pos (ht i).2
  have z0 : (f.map (residue v.W)).Z = 0 := v.red_pos w
  have a1 : (f.map (residue v.W)).E = 1 := map_one _
  have eq := capC_limit a1 z0 pp tt t
  apply (eq_div_iff (by norm_num : (4:ℝ) ≠ 0)).mpr
  rw [mul_comm]
  apply ((residue v.W).comp c).injective
  rw [map_mul,map_ofNat]
  exact eq

end

end QS.RankTransverse.V
