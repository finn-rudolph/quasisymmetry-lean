module

public import QS.Proofs.QuarticRigidityDeep
public import QS.Lib.QuarticRigidityGerm
public import QS.Lib.QuarticRigidityJacobian
import QS.Lib.PressureRowModelVars
import Mathlib.Tactic.IntervalCases

/-! The bounded terminal uses derivatives seven and eight. In the
Jacobian only Xl takes the degree-three truncation. -/

@[expose] public section


namespace QS.Quartic.Tables

noncomputable section

open PressureInput PressureRowModel Cert Pole
open scoped ContDiff

variable {d : PressureData} {J : Set ℝ} {k s : ℝ}

theorem short_eval {K : Type*} [CommRing K] {a b : ℕ → K}
    (ha : ∀ i, i ≠ 62 → i ≠ 63 → a i = b i)
    {P : CPoly} (hp : shortP P = true) : eval a P = eval b P := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [shortP,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [eval_cons,eval_cons,ih hp.2]
    have hh : mono a t.2 = mono b t.2 := by
      unfold mono
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : digit t.2 i = 0
      · rw [h,pow_zero,pow_zero]
      rw [ha i (fun e => h (e.symm ▸ hp.1.1)) (fun e => h (e.symm ▸ hp.1.2))]
    rw [hh]

theorem deep_eq (d : PressureData) (i : ℕ) (ha : i ≠ 62) (hb : i ≠ 63) :
    deep d i = coords d (jets d) i := by simp [deep,ha,hb]

theorem rep_deep {m : ℕ} {f : Pressure.Poly} {t : OTab}
    (h : Rep (coords d (jets d)) J m f t) (hs : shortO t = true) :
    Rep (deep d) J m f t := by
  rcases t with _ | ⟨N,T⟩
  · simp only [Rep]
  have he (l : ℝ) : tpoly (deep d) l T = tpoly (coords d (jets d)) l T := by
    simp only [shortO] at hs
    clear h
    induction T with
    | nil => rfl
    | cons a T ih =>
      simp only [List.all_cons,Bool.and_eq_true] at hs
      have hv : val (deep d) l a.2 = val (coords d (jets d)) l a.2 :=
        short_eval (fun i r u => congrFun (deep_eq d i r u) l) hs.1
      rw [tpoly_cons, tpoly_cons,hv,ih hs.2]
  simp only [Rep] at h ⊢
  intro l hl
  rw [he]
  exact h l hl

theorem deep_env (h : FixedK d J k) : Env (deep d) J deepRates deepConsts where
  isOpen := h.regular.isOpen
  smooth i := by
    unfold deep
    split_ifs
    · exact contDiffOn_iterate_deriv h.regular.isOpen (contDiffOn_Yc h.regular) _
    · exact contDiffOn_iterate_deriv h.regular.isOpen (contDiffOn_Yc h.regular) _
    · exact (jet_env h).smooth _
  rates c hc l hl := by
    simp only [deepRates, jetRates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
    all_goals try (simp only [val_atom]; rfl)
    change deriv d.x l = val (deep d) l fixedRate
    rw [fixed_rate_val h l hl]
    symm
    exact short_eval (fun i r u => congrFun (deep_eq d i r u) l) (by decide)
  consts i hi l hl := by
    have hle : i < 62 := by
      simp only [deepConsts,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,
        List.not_mem_nil,or_false] at hi
      rcases hi with h0 | ⟨j,hj,rfl⟩ <;> omega
    rw [deep_eq d i (by omega) (by omega)]
    apply fixed_consts h _ i _ l hl
    have he : deepConsts ⊆ fixedConstants := by decide
    exact he hi
  guards := (jet_env h).guards

theorem deep_ok (h : FixedK d J k) : InsOk (deep d) J d 4 deepIns := by
  have hi := jet_ins_ok h (n := 4) (by decide) (by decide)
  refine ⟨hi.pos,deep_env h,fun m => rep_deep (hi.k m) (by decide),
    fun m => rep_deep (hi.τ m) (by decide),fun m => rep_deep (hi.σ m) (by decide),
    fun m => rep_deep (hi.ki m) (by decide), fun m => rep_deep (hi.k2i m) (by decide),
    ?_,rep_deep hi.density (by decide +kernel), rep_deep hi.longitudinal (by decide +kernel),
    rep_deep hi.radial (by decide +kernel),rep_deep hi.angular (by decide +kernel),
    rep_deep hi.speed (by decide +kernel)⟩
  intro l hl
  rw [hi.nk l hl]
  symm
  exact short_eval (fun i r u => congrFun (deep_eq d i r u) l) (by decide)

def clipped4 (I : Ins) (x : TTab) : TTab :=
  let t := mulO B (cstO 4 [(1,0)]) (hcO 4 (eulerO 4 I x))
  let y : TTab := ⟨x.N, x.L, subO x.T t⟩
  let a := mulR B I.k2i (hcO 4 (longO 4 I y))
  let z : TTab := ⟨addO x.N a, x.L, y.T⟩
  let det := jacOf 3 I z (xlP 3 I (clip 3 z))
  let b := mulR B I.k (intVO (Nat.factorial 4) (hcO 3 det))
  ⟨z.N, subO z.L b, z.T⟩

theorem clipped4_ok {d : PressureData} {J : Set ℝ} {x : ℕ → ℝ → ℝ} {I : Ins} {t : TTab}
    (hi : InsOk x J d 4 I) (hx : RepT x J B (Pressure.shape d 3) t) :
    RepT x J B (Pressure.beforeFree d 4 (Pressure.shape d 3)) (clipped4 I t) := by
  have he := rep_euler hi (hx.mono (by decide))
  unfold clipped4
  refine rep_beforeAB (n := 4) hx (rep_mul (rep_scalar_inv (by decide)) (rep_hc he le_rfl)) ?_ ?_
  · intro X hX
    exact rep_mulR hi.env.guards (hi.k2i B) (rep_hc (rep_long hi (hX.mono (by decide))) le_rfl)
  · intro X hX
    have hk := hi.mono (k := 3) (by decide) (by decide)
    have hd := rep_xlP hk (rep_clip (hX.mono (by decide)))
    have hy := hX.mono (m := 3+1) (by decide)
    exact rep_mulR hi.env.guards (hi.k B) (rep_intV (n := 63)
      (rep_hc (rep_sub (rep_detP (rep_Xu hy) (rep_Xv hy) hd) hk.density) le_rfl))

def bounded := clipped4 deepIns (shapeO 4 deepIns 3)

theorem bounded_row {d : PressureData} {J : Set ℝ} {k : ℝ} (h : FixedK d J k) :
    Rep (deep d) J 4 (Pressure.terminal d (Pressure.shape d 4) 4)
      (terminalO 4 deepIns (advT 4 deepIns 4 bounded) 4) := by
  have hi := deep_ok h
  have hx := rep_advT hi (clipped4_ok hi (rep_shape hi (by decide) 3 (by decide))) le_rfl (by decide) (by decide)
  exact rep_terminal hi (hx.mono (by decide)) le_rfl (by decide)

end

end QS.Quartic.Tables
