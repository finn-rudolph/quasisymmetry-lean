module

public import QS.Proofs.PlaceMixtureSubstitute
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the table on the three scalar classes. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Pull.Branch

open Cert Formula Face Rows

noncomputable section

def third (b : Branch) (e : ℕ → ℂ) := if b = .slow then coef e else e 35*e 2

def base (b : Branch) (e : ℕ → ℂ) (V M t : ℂ) : ℕ → ℂ
  | 0 => V
  | 1 => M
  | 2 => b.third e
  | 3 => t
  | 4 => e 30
  | 5 => e 36*e 2
  | _ => 0

def data (b : Branch) (e : ℕ → ℂ) (V M t k z a g : ℂ) : ℕ → ℂ
  | 6 => k
  | 7 => k⁻¹
  | 8 => e 2
  | 9 => e 3
  | 10 => a
  | 11 => a⁻¹
  | 12 => z
  | 13 => z⁻¹
  | 14 => g
  | 15 => g⁻¹
  | 16 => 1/3528
  | 17 => 3528
  | i => if i < 6 then b.base e V M t i else e (i-18)

def tail (b : Branch) (e : ℕ → ℂ) (g a V : ℂ) : Prop :=
  match b with
  | .main => FullTail e (-1) g a V ∧ g*(4*V-1) = 2*V-1
  | .exceptional => FullTail e (-1) g a V ∧ g = -1/2
  | .slow => SlowTail e (-2/3) g a V

variable {b : Branch} {e : ℕ → ℂ} {V M t k z a g : ℂ}

structure Layout (b : Branch) (u e : ℕ → ℂ) (g a : ℂ) : Prop where
  rate : b.speed.val u = b.R
  scale : e 2^2 = a*b.ratio.val u
  wd : b.W.val u = e 35*e 2
  dval : b.d.val u = coef e
  bval : b.b20.val u = e 25
  delta : b.gap.val u = e 27-e 25
  cubic : b.diff.val u = e 28-e 30
  link : g*b.den.val u = b.amp.val u

theorem layout (h : b.tail e g a V) :
    Layout b (b.data e V M t k z a g) e g a := by
  cases b with
  | main =>
    obtain ⟨⟨-,h₂,hδ,hC,hd,-,hB⟩,hg⟩ := h
    constructor <;> norm_num [speed,R,ratio,W,d,b20,gap,diff,den,amp,val_sc,val_subF,val,tri,
      val_power,divF,frac,data,base,third]
    all_goals first | exact hg | linear_combination h₂ | linear_combination -hd |
      linear_combination -hB/72 | linear_combination -hδ | linear_combination -hC
  | exceptional =>
    obtain ⟨⟨-,h₂,hδ,hC,hd,-,hB⟩,hg⟩ := h
    constructor <;> norm_num [speed,R,ratio,W,d,b20,gap,diff,den,amp,val_sc,val_subF,val,tri,
      val_power,divF,frac,data,base,third]
    all_goals first | linear_combination 2*hg | linear_combination h₂ | linear_combination -hd |
      linear_combination -hB/72 | linear_combination -hδ | linear_combination -hC
  | slow =>
    obtain ⟨-,hg,h₂,hδ,hC,hW,hB⟩ := h
    constructor <;> norm_num [speed,R,ratio,W,d,b20,gap,diff,den,amp,val_sc,val_subF,val,tri,
      val_power,divF,frac,data,base,third]
    all_goals first | exact hg | linear_combination h₂ | linear_combination -hW/28 |
      linear_combination (5*hW/2-hB)/196 | linear_combination -hδ | linear_combination -hC

theorem match_args (hp : Parameters e b.R g a V M) (h : b.tail e g a V) :
    (fun i => (b.subst i).val (b.data e V M t k z a g)) = args e b.R V a k t z := by
  have H := layout (M := M) (t := t) (k := k) (z := z) h
  have h2 := hp.inv
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 30 => simp [subst,val,args,data,base]
  | 6 => simpa [args,subst] using H.rate
  | 9 => norm_num [args,subst,frac,val_sc,val,data]
  | 25 => exact H.bval
  | 26 => simp [subst,val,args,hp.b11]
  | 27 => simp only [subst,val,H.bval,H.delta]; simp [args]
  | 28 => simp only [subst,val,H.cubic]; simp [data,base,args]
  | 31 => simp [subst,val,args,data,hp.c03]
  | 32 => simp [subst,val,args,hp.j2]
  | 34 => simp [subst,val,args,hp.slot]
  | 35 => simp only [subst,val,H.wd]; simp [data,args,mul_assoc,h2]
  | 36 => simp [subst,val,args,data,base,mul_assoc,h2]
  | 37 =>
    simp only [subst,val_subF,val_sc,val,H.bval,H.delta,H.dval]
    norm_num [coef,args]; ring
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 29 | 33 => rfl
  | i + 38 =>
    rw [subst,args,val,data] <;> try omega
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,Algebra.algebraMap_self_apply]

theorem moves_good (hp : Parameters e b.R g a V M) (h : b.tail e g a V)
    (hk : k ≠ 0) (hD : a*k^2 = t*(t-V)-V*M) (hz : z^2 = t*(1-t)+M)
    (hn : z ≠ 0) (p : CPoly) :
    ∀ c ∈ b.moves p, Move.Good (b.data e V M t k z a g) c := by
  let u := b.data e V M t k z a g
  have H := layout (M := M) (t := t) (k := k) (z := z) h
  have aux (q : CPoly) (i d : ℕ) (A B : Formula) (h₁ : u i^d*B.val u = A.val u)
      (h₂ : u i*u (i+1) = 1) : Move.Good u (clear q i d A B) := ⟨h₁,h₂⟩
  intro c hc
  simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> apply aux
  · norm_num [u,data,val]
  · norm_num [u,data]
  · simp [D₀,val_subF,val,u,data,base,← hD,mul_comm a,mul_assoc,hp.na]
  · simp [u,data,hk]
  · simpa [val,u,data] using H.scale
  · exact hp.inv
  · simpa [circle,val_subF,val,u,data,base] using hz
  · simp [u,data,hn]
  · simpa [square,val,val_subF,u,data,base,sqF,pow_two,mul_assoc] using hp.square
  · simp [u,data,hp.na]
  · rw [pow_one]; exact H.link
  · simp [u,data,hp.ng]


theorem drop_zero (u : ℕ → ℂ) (p : CPoly) :
    eval u (p.filter (fun t => decide (t.1 ≠ 0))) = eval u p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp at ih
    by_cases h : e.1 = 0 <;> simp [h,ih]

theorem cleaned_eval (u : ℕ → ℂ) {p : CPoly}
    (hs : p.all (fun t => (b.rawTerm t).safe) = true) :
    eval u (b.cleaned p) = (substitute vector 39 p).val (fun i => (b.subst i).val u) := by
  rw [cleaned,drop_zero,eval_sumAll]
  induction p with
  | nil => simp [substitute,zeroF,val]
  | cons t p ih =>
    rw [List.all_cons,Bool.and_eq_true] at hs
    rw [List.map_cons,sumEval_cons,eval_poly _ hs.1,rawTerm,rebase_ok,ih hs.2,substitute,val]

theorem normalized_zero (hp : Parameters e b.R g a V M) (h : b.tail e g a V)
    {p : CPoly} (hc : b.good p = true)
    (hk : k ≠ 0) (hD : a*k^2 = t*(t-V)-V*M) (hz : z^2 = t*(1-t)+M)
    (hn : z ≠ 0) (he : eval (point e b.R V a k t z) p = 0) :
    eval (b.data e V M t k z a g) (b.normalized p) = 0 := by
  simp only [good,Bool.and_eq_true] at hc
  apply reduce_zero (moves_good hp h hk hD hz hn _) hc.2
  rw [cleaned_eval _ hc.1.2,match_args hp h,val_substitute _ _ hc.1.1]
  exact he


end
end QS.PressurePlace.LiftJet.Spin.Pull.Branch
