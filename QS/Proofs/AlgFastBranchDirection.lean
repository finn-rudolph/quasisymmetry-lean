module

public import QS.Proofs.AlgFastBranchSigned
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The residue in P. A sign is attached to a place, and need not
be globally constant as the place varies. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open MomentField

noncomputable section

namespace Place

variable {k G x y : Germ} {v : Place k G}

theorem Small.at_zero (hx : v.Small x) : v.At x 0 := by
  unfold At
  rwa [map_zero,sub_zero]

theorem Small.bounded (hx : v.Small x) : OrdGe v.o x 0 :=
  hx.imp_right le_of_lt

theorem Small.add (hx : v.Small x) (hy : v.Small y) : v.Small (x+y) := by
  by_cases h : x+y = 0
  · exact .inl h
  rcases hx with rfl|hx
  · rwa [zero_add]
  rcases hy with rfl|hy
  · rw [add_zero]; exact .inr hx
  by_cases hx' : x = 0
  · rw [hx',zero_add]; exact .inr hy
  by_cases hy' : y = 0
  · rw [hy',add_zero]; exact .inr hx
  exact .inr ((lt_min hx hy).trans_le (v.order.add _ _ hx' hy' h))

theorem Small.neg (hx : v.Small x) : v.Small (-x) := by
  by_cases h : x = 0
  · exact .inl (by rw [h,neg_zero])
  exact .inr (by rw [v.order.neg h]; exact hx.resolve_left h)

theorem Small.sub (hx : v.Small x) (hy : v.Small y) : v.Small (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Small.scale (hx : v.Small x) (hy : OrdGe v.o y 0) : v.Small (y*x) := by
  by_cases h : x = 0
  · exact .inl (by rw [h,mul_zero])
  have hh := v.order.ge_mul hy (OrdGe.of_eq (rfl : v.o x = v.o x))
  rw [zero_add] at hh
  exact hh.imp_right (lt_of_lt_of_le (hx.resolve_left h))

theorem bounded (v : Place k G) (hy : y ∈ base k) : OrdGe v.o y 0 := by
  by_cases h : y = 0
  · exact .inl h
  exact .inr (v.trivial y hy h).ge

theorem Small.unique (hx : v.Small x) (h : x ∈ base k) : x = 0 := by
  by_contra he
  exact (hx.resolve_left he).ne' (v.trivial _ h he)

end Place

variable {w : Polar}

structure Direction (v : Place w.k w.G) (u : Signed w) : Prop where
  pole : v.Small w.c
  x : v.Small w.x
  a : v.Small w.a
  t : v.At w.v (-u.j)
  b : v.At w.B (2*u.j)
  s : v.At w.S (-4*u.j)

def Principal (w : Polar) : Prop :=
  ∀ v : Place w.k w.G, ∃ u : Signed w, Direction v u

namespace Direction

variable {v : Place w.k w.G} {u : Signed w} (h : Direction v u)
include h

theorem t_small : v.Small (u.t-1) := by
  have he := h.t
  unfold Place.At at he
  rw [map_neg] at he
  have hs : u.t-1 = u.J*(w.v- -u.J) := by
    unfold Signed.t
    linear_combination -u.sign
  rw [hs]
  exact he.scale (v.bounded ((base w.k).algebraMap_mem u.j))

theorem b_small : v.Small (u.b-2) := by
  have he := h.b
  unfold Place.At at he
  rw [map_mul,map_ofNat] at he
  have hs : u.b-2 = -u.J*(w.B-2*u.J) := by
    unfold Signed.b
    linear_combination -2*u.sign
  rw [hs]
  exact he.scale (v.bounded (neg_mem ((base w.k).algebraMap_mem u.j)))

theorem s_small : v.Small (u.s+4) := by
  have he := h.s
  unfold Place.At at he
  rw [map_mul,map_neg,map_ofNat] at he
  have hs : u.s+4 = -u.J*(w.S- -4*u.J) := by
    unfold Signed.s
    linear_combination 4*u.sign
  rw [hs]
  exact he.scale (v.bounded (neg_mem ((base w.k).algebraMap_mem u.j)))

omit h in
theorem norm_small (v : Place w.k w.G) : v.Small w.Y := by
  right
  rw [Polar.Y,v.order.div (pow_ne_zero _ w.hk.ne_zero) w.hg,v.pole,
    v.trivial _ (pow_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)) _)
      (pow_ne_zero _ w.hk.ne_zero)]
  norm_num

end Direction

structure OnSurface (w : Polar) : Prop where
  k : w.k ∈ surfaceField w.k w.G
  x : w.x ∈ surfaceField w.k w.G
  v : w.v ∈ surfaceField w.k w.G
  a : w.a ∈ surfaceField w.k w.G
  B : w.B ∈ surfaceField w.k w.G
  S : w.S ∈ surfaceField w.k w.G
  Y : w.Y ∈ surfaceField w.k w.G
  c : w.c ∈ surfaceField w.k w.G

theorem Principal.surface (h : Principal w) (ht : w.G ∉ alg w.k) : OnSurface w := by
  let K := IntermediateField.adjoin ℂ ({w.G,w.k} : Set Germ)
  have hb (a : Germ) (ha : a ∈ K) : a ∈ surfaceField w.k w.G :=
    (surfaceField w.k w.G).algebraMap_mem ⟨a,ha⟩
  have hk := hb w.k (IntermediateField.subset_adjoin ℂ _ (by simp))
  have hg := hb w.G (IntermediateField.subset_adjoin ℂ _ (by simp))
  refine ⟨hk,?_,?_,?_,?_,?_,div_mem (pow_mem hk _) hg,?_⟩
  all_goals
    apply of_residues ht
    intro v
    obtain ⟨u,hu⟩ := h v
  · exact ⟨_,hu.x.at_zero⟩
  · exact ⟨_,hu.t⟩
  · exact ⟨_,hu.a.at_zero⟩
  · exact ⟨_,hu.b⟩
  · exact ⟨_,hu.s⟩
  · exact ⟨_,hu.pole.at_zero⟩

theorem OnSurface.scalar (h : OnSurface w) (c : ℂ) :
    algebraMap ℂ Germ c ∈ surfaceField w.k w.G :=
  (surfaceField w.k w.G).algebraMap_mem (algebraMap ℂ (IntermediateField.adjoin ℂ {w.G,w.k}) c)

theorem OnSurface.two (h : OnSurface w) (u : Signed w) : Two u.ring := by
  have hj := h.scalar u.j
  have hp : w.p ∈ surfaceField w.k w.G := by
    rw [← inv_inv w.p]
    exact inv_mem h.c
  apply two_of_surface (k := w.k) (G := w.G)
  exact u.induct _ (fun _ _ => add_mem) (fun _ _ => mul_mem) h.scalar h.x
    (mul_mem hj h.v) h.a (mul_mem (neg_mem hj) h.B) (mul_mem (neg_mem hj) h.S)
    h.Y h.c (div_mem hp h.k) (inv_mem (sub_mem (one_mem _) h.x))

end

end QS.ParticularAlg.Fast.Branch
