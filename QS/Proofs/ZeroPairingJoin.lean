module

public import QS.Statements.ZeroPairingJoin
import QS.Proofs.ZeroJoinLocal
import QS.Proofs.ZeroJoinHighGeometry

/-! `ZeroPairingJoin`. Only the slow test uses variation of strength. -/

open QS Metric in
public theorem QS.ZeroPairingJoin.proof : QS.ZeroPairingJoin := by
  intro V B p s I band leaves Φ K Ψ A a act o e he D hD t₀ ht₀ hA hflat
  have speed := (act.no_common_zero t₀ (hD.1 ht₀)).resolve_left fun hn => hn hA
  have h : JoinSetting V B p s I Φ K Ψ A a o e t₀ :=
    ⟨band, act, he, hD.1 ht₀, speed, hflat⟩
  obtain ⟨c, hc⟩ := h.center
  obtain ⟨α,U,hα,ha,r₀,hr₀,hin⟩ := h.meridian_inputs hc
  have H := hin r₀ ⟨hr₀, le_rfl⟩ 1 (Or.inl rfl)
  obtain ⟨X,M,N,v,hrep⟩ := leaves t₀ h.mem
  obtain ⟨ε,-,horb⟩ := act.orbit t₀ h.mem X M N v hrep
  let b : Meridian.High.Join 0 :=
    ⟨V,B,p,s,I,Φ,K,Ψ,A,a,o,e,t₀,c,α,U,h,⟨X,M,N,ε,hrep.1,horb⟩,hc,hα.trans hA,ha,
      (self_subset_cthickening _).trans H.slabs.inside,
      fun x hx i => ⟨(H.jets x hx i).1,(H.jets x hx i).2.1⟩⟩
  obtain ⟨W,hWo,hSW,hW⟩ := h.local_rotation hc ha hr₀ hin
    (fun _ hx => Meridian.High.Join.tests (b := b) hx leaves)
    (fun r hr τ hτ => h.fixed_mode ha (hα.trans hA) (hin r hr τ hτ) hr.1 hτ)
  exact collar_of_open band hD ht₀ hWo hSW hW
