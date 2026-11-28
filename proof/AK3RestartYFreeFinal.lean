import AK3RestartYFreeOrbit
import Mathlib.Tactic.Group

namespace AK3.RestartFreeY
open AK3.Class31Orbit (fQuot fx fy)
open AK3.RestartBands (baseL U V0 W)
open AK3.RestartCoset
noncomputable section

theorem point_reachable (J : Subgroup fQuot) (c q : Cos J) :
    ∃ g : fQuot, rightMove J g c = q := by
  induction c using Quotient.ind with
  | _ s =>
    induction q using Quotient.ind with
    | _ t =>
      refine ⟨s⁻¹*t,?_⟩
      change rightMove J (s⁻¹*t) (coset J s) = coset J t
      rw [rightMove_mk,← mul_assoc,mul_inv_cancel,one_mul]

theorem fix_shifted (J : Subgroup fQuot) (g : fQuot) (hg : g∈J) :
    Fix J (coset J (fx*fx)) (shifted g) := by
  change rightMove J (shifted g) (coset J (fx*fx)) = coset J (fx*fx)
  have e : fx*fx*shifted g = g*(fx*fx) := by unfold shifted; group
  have h : rightMove J g (coset J 1) = coset J 1 := (rightPerm_base_iff J g).mpr hg
  rw [rightMove_mk,e,← show rightMove J (g*(fx*fx)) (coset J 1) =
    coset J (g*(fx*fx)) by rw [rightMove_mk,one_mul],rightMove_mul,h,rightMove_mk,one_mul]

theorem period_one_of_nonzero (J : Subgroup fQuot) (c : Cos J)
    (hU : Fix J c Up) (hV : Fix J c Vp) (hW : Fix J c Wp)
    {n : ℤ} (hn : n ≠ 0) (hp : Period J c n) :
    Period J c 1 ∧ ∀ q : Cos J, YOrbit J c q := by
  obtain ⟨d,_,hd,h3,h4⟩ := coprime_period J c hU hn hp
  have all (q : Cos J) : YOrbit J c q := by
    obtain ⟨g,hg⟩ := point_reachable J c q
    rw [← hg]
    exact (preserves_all J c d hd h3 h4 hV hW g).1 _ (orbit_base J c)
  have Wfix : rightMove J Wp c = c := hW
  have mid : rightMove J Up (rightMove J tStep⁻¹ c) = rightMove J tStep⁻¹ c := by
    apply (rightPerm J tStep).injective
    change rightMove J tStep (rightMove J Up (rightMove J tStep⁻¹ c)) =
      rightMove J tStep (rightMove J tStep⁻¹ c)
    calc
      _ = rightMove J (tStep⁻¹ * Up * tStep) c := by rw [rightMove_mul,rightMove_mul]
      _ = c := by rw [← wp_conj,Wfix]
      _ = _ := by rw [← rightMove_mul,inv_mul_cancel,rightMove_one]
  obtain ⟨k,hk⟩ := all (rightMove J tStep⁻¹ c)
  obtain ⟨l,hl⟩ := orbit_multiple J c d 3 hd h3 k
  have hkl : rightMove J (fy^(3*l)) c = rightMove J tStep⁻¹ c := hl.symm.trans hk
  have pf : Period J c l := by
    have hfixed : rightMove J Up (rightMove J (fy^(3*l)) c) =
        rightMove J (fy^(3*l)) c := by rw [hkl,mid]
    have hh : rightMove J Up (rightMove J (fy^(3*l)) c) =
        rightMove J (fy^(4*l)) c := by
      have hU' : rightMove J Up c = c := hU
      rw [← rightMove_mul,comm_power_int Up 3 4 up_shift l,rightMove_mul,hU']
    have p := period_sub_of_eq J c (4*l) (3*l) (hh.symm.trans hfixed)
    have ep : 4*l - 3*l = l := by omega
    rwa [ep] at p
  have ht : Fix J c tStep⁻¹ := by
    have h3l := period_mul_right J c pf 3
    have h3l' : rightMove J (fy^(3*l)) c = c := by
      rw [mul_comm]; exact h3l
    exact hkl.symm.trans h3l'
  have h16 : Period J c 16 := by
    have ht' : Fix J c tStep := by simpa only [inv_inv] using fix_inv J c ht
    have hh := fix_mul J c (fix_mul J c ht' ht') ht'
    rwa [t_cube] at hh
  have h12 : Period J c 12 := (period_34 J c hU 4).2 h16
  have h4p : Period J c 4 := period_sub J c h16 h12
  have h3p : Period J c 3 := (period_34 J c hU 1).2 h4p
  exact ⟨period_sub J c h4p h3p,all⟩

theorem y_free (J : Subgroup fQuot) (hL : baseL ≤ J) (hproper : J ≠ ⊤)
    (q : Cos J) (n : ℤ) (hn : n ≠ 0) :
    rightMove J (fy^n) q ≠ q := by
  intro e
  let c := coset J (fx*fx)
  obtain ⟨g,hg⟩ := point_reachable J c q
  rw [← hg] at e
  obtain ⟨m,hm,mp⟩ := transport_period J g c n hn e
  have mU : U∈J := hL (Subgroup.subset_closure (by simp))
  have mV : V0∈J := hL (Subgroup.subset_closure (by simp))
  have mW : W∈J := hL (Subgroup.subset_closure (by simp))
  obtain ⟨h1,all⟩ := period_one_of_nonzero J c (fix_shifted J U mU)
    (fix_shifted J V0 mV) (fix_shifted J W mW) hm mp
  have eq (r : Cos J) : r = c := by
    obtain ⟨k,hk⟩ := all r
    have h := period_mul_right J c h1 k
    rw [one_mul] at h
    exact hk.symm.trans h
  apply hproper
  apply top_unique
  intro b _
  apply (rightPerm_base_iff J b).mp
  exact (eq _).trans (eq _).symm

end
open Lean in
run_cmd do
  for n in [``period_one_of_nonzero,``y_free] do
    let used ← Lean.collectAxioms n
    unless used.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"Unexpected axioms: {used}"
end AK3.RestartFreeY
