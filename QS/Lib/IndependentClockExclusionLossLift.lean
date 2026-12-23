module

public import QS.Lib.IndependentClockExclusionLossEnv
import QS.Lib.ActiveClockFieldInfinity
import QS.Lib.CertSum

/-! Any expansion homomorphism on the first valuation ring transports
all four complete equations, including every power of H. In particular
one can use the identities about explicit powers before passing to the
first residue, which would discard all the transported harmonics. -/

@[expose] public section

namespace QS.ClockExclusion

open Cert RowLift PressurePlace

noncomputable section

variable {K : Type*} [CommRing K]

namespace Harmonic

def row (H : K) (z : ℕ → K) (d : ℤ) (p : CPoly) :=
  (p.map (fun v => (v.1:K)*mono z v.2*H^(loss d v.2).toNat)).sum

theorem single (H : K) (z : ℕ → K) (d h : ℤ) (p : CPoly)
    (hh : ∀ v ∈ p, loss d v.2 = h) :
    row H z d p = eval z p*H^h.toNat := by
  induction p with
  | nil => simp [row]
  | cons v p ih =>
    simp only [List.forall_mem_cons] at hh
    rw [eval_cons,add_mul,← ih hh.2]
    simp only [row,List.map_cons,List.sum_cons,hh.1]

theorem single_part (H : K) (z : ℕ → K) (count : ℕ → ℕ) (d h : ℤ) (p : CPoly) :
    row H z d (part count d h p) = eval z (part count d h p)*H^h.toNat := by
  apply single
  intro v hv
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hv).2).2

end Harmonic

namespace Site.Fibre

open ActiveClock Harmonic

variable {u : Site} (f : u.Fibre) (φ : u.Loc →+* K)

def baseMap (u : Site) : ℂ →+* u.Loc := u.locMap.comp u.scalar

theorem base_germ (u : Site) (a : ℂ) : u.germ (baseMap u a) = c a := rfl

def dataAt := view (φ.comp (baseMap u)) (orientation f.r) u.N (φ ∘ f.slot)

theorem data_inputs : inputs (f.dataAt φ) = φ ∘ f.slot := by
  apply inputs_view _ _ _ _ (Site.j_ne _) u.N_ne
  · have he : f.slot 0 = 1 := by
      apply u.germ_inj
      rw [f.slot_eq,map_one,show Edge.base.w 0 = 1 by decide,zpow_one,
        show u.jets 0 = u.k from rfl,Site.H,mul_inv_cancel₀ u.kn]
    simp [he]
  · have he : f.slot 1 = 1 := by
      apply u.germ_inj
      rw [f.slot_eq,map_one,show Edge.base.w 1 = -1 by decide,zpow_neg,zpow_one,u.jet1,
        Site.H,mul_inv_cancel₀ (inv_ne_zero u.kn)]
    simp [he]
  · apply congrArg φ
    apply u.germ_inj
    rw [f.slot_eq,show Edge.base.w 2 = 0 by decide,zpow_zero,mul_one,u.jet2]
    rfl
  apply congrArg φ
  apply u.germ_inj
  rw [f.slot_eq,show Edge.base.w 3 = 0 by decide,zpow_zero,mul_one,Site.jets,
    jet_n_inv,base_germ,show c u.N⁻¹ = (c u.N)⁻¹ by exact map_inv₀ c u.N]
  rfl

theorem read_part {p : CPoly} {F : Formula} {d h : ℤ} {count : ℕ → ℕ}
    (ht : matchesRow (part count d h p) F = true) :
    row (φ (param u)) (φ ∘ f.slot) d (part count d h p) =
      F.val (f.dataAt φ) * φ (param u)^h.toNat := by
  rw [single_part]
  congr 1
  conv_lhs => rw [← f.data_inputs φ]
  apply Harmonic.read _ _ _ ht
  · change (φ.comp (baseMap u) (orientation f.r))^2 = -1
    rw [← map_pow,j_sq,map_neg,map_one]
  change φ.comp (baseMap u) u.N * φ.comp (baseMap u) u.N⁻¹ = 1
  rw [← map_mul,mul_inv_cancel₀ u.N_ne,map_one]

theorem mapped {p : CPoly} {d : ℤ} (hc : allowed d p = true)
    (hv : eval u.jets p = 0) : row (φ (param u)) (φ ∘ f.slot) d p = 0 := by
  have he : (p.map (f.term d)).sum = 0 :=
    u.germ_inj (by rw [f.scaled hc,hv,zero_mul,map_zero])
  have hz := congrArg φ he
  simpa only [map_list_sum,List.map_map,Function.comp_def,term,map_mul,map_intCast,
    map_pow,mono,map_prod,map_zero,Harmonic.loss,row] using hz

theorem all_rows :
    row (φ (param u)) (φ ∘ f.slot) 2 jet_Q2_0 = 0 ∧
    row (φ (param u)) (φ ∘ f.slot) 3 jet_C_0 = 0 ∧
    row (φ (param u)) (φ ∘ f.slot) 2 jet_M_0 = 0 ∧
    row (φ (param u)) (φ ∘ f.slot) 4 jet_N_0 = 0 :=
  ⟨f.mapped φ caps.1 u.data.four_rows.1.q, f.mapped φ caps.2.1 u.data.four_rows.1.c,
    f.mapped φ caps.2.2.1 u.data.four_rows.1.m, f.mapped φ caps.2.2.2 u.data.four_rows.2⟩

end Site.Fibre
end
end QS.ClockExclusion
