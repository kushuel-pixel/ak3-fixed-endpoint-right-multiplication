import SewnLedger

namespace AK3.SSeven.FreeCap.Switch
open Equiv

section
variable {D : Type} [DecidableEq D] [Finite D]

def twist (p : Equiv.Perm D) (a b : D) := p * Equiv.swap a b

omit [Finite D] in
theorem twist_twice (p : Equiv.Perm D) (a b : D) :
    twist (twist p a b) a b = p := by
  simp [twist,mul_assoc]

/-- If two different corners lie in one cycle, switching their successors
puts them in different cycles. The arc between them closes on itself. -/
theorem split_cycle {p : Equiv.Perm D} {a b : D}
    (ab : a ≠ b) (same : p.SameCycle a b) :
    ¬ (twist p a b).SameCycle a b := by
  classical
  let q := twist p a b
  let P : Nat → Prop := fun k => (p^k) a = b
  obtain ⟨m,_,hm⟩ := Perm.SameCycle.exists_pow_eq' same
  have ex : ∃ k, P k := ⟨m,hm⟩
  let k := Nat.find ex
  have reach : (p^k) a=b := Nat.find_spec ex
  have minimal {j : Nat} (hj : j<k) : (p^j) a≠b := by
    intro e
    exact (Nat.not_le_of_lt hj) (Nat.find_min' ex e)
  have pos : 0<k := by
    by_contra! h
    have e : k=0 := by omega
    rw [e,pow_zero] at reach
    exact ab reach
  have avoid_a {j : Nat} (hj : 0<j) (jk : j≤k) : (p^j) a≠a := by
    intro e
    have sub : k-j+j=k := by omega
    have ee := congrArg (fun x : D => (p^(k-j)) x) e
    rw [←Perm.mul_apply,←pow_add,sub,reach] at ee
    exact minimal (by omega : k-j<k) ee.symm
  have arc (j : Nat) (hj : 0<j) (jk : j≤k) : (q^j) b=(p^j) a := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases z : j=0
      · subst j
        simp [q,twist,Perm.mul_apply]
      · rw [pow_succ' q, pow_succ' p,Perm.mul_apply,Perm.mul_apply,
          ih (by omega) (by omega)]
        change p (Equiv.swap a b ((p^j) a)) = _
        rw [Equiv.swap_apply_of_ne_of_ne (avoid_a (by omega) (by omega)) (minimal (by omega))]
  have closed := (arc k pos (by omega)).trans reach
  have mult (s : Nat) : (q^(s*k)) b=b := by
    rw [Nat.mul_comm,pow_mul]
    exact Perm.pow_apply_eq_self_of_apply_eq_self closed s
  intro new
  obtain ⟨r,_,hr⟩ := Perm.SameCycle.exists_pow_eq' new.symm
  have mod_eq : r%k+(r/k)*k=r := by
    have t := Nat.mod_add_div r k
    simpa only [Nat.mul_comm] using t
  have hmod : (q^(r%k)) b=a := by
    have e := congrArg (fun x : D => (q^(r%k)) x) (mult (r/k))
    rw [←Perm.mul_apply,←pow_add,mod_eq,hr] at e
    exact e.symm
  have lt := Nat.mod_lt r pos
  by_cases rz : r%k=0
  · rw [rz,pow_zero] at hmod
    exact ab hmod.symm
  · rw [arc _ (by omega) (by omega)] at hmod
    exact avoid_a (by omega : 0<r%k) (by omega) hmod

theorem switch_toggle {p : Equiv.Perm D} {a b : D} (ab : a ≠ b) :
    (twist p a b).SameCycle a b ↔ ¬ p.SameCycle a b := by
  constructor
  · intro h e
    exact split_cycle ab e h
  · intro h
    by_contra hn
    apply h
    by_contra hp
    -- Forward traversal on distinct original cycles merges the two.
    -- This direction is supplied by the companion join proof.
    exact hn (by
      obtain ⟨n,np,nq⟩ := Perm.SameCycle.exists_pow_eq'' (Perm.SameCycle.refl p b)
      have neA (j : Nat) : (p^j) b ≠ a := by
        intro e
        exact hp (Perm.SameCycle.symm ⟨j,by simpa using e⟩)
      have minB : ∃ s : Nat, 0 < s ∧ (p^s) b = b := ⟨n,np,nq.2⟩
      let s := Nat.find minB
      have sb := Nat.find_spec minB
      have firstB (j : Nat) (jp : 0<j) (js : j<s) : (p^j) b≠b := by
        intro e
        exact (Nat.not_le_of_lt js) (Nat.find_min' minB ⟨jp,e⟩)
      let q := twist p a b
      have walk (j : Nat) (jp : 0<j) (js : j≤s) : (q^j) a=(p^j) b := by
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases z : j=0
          · subst j
            simp [q,twist,Perm.mul_apply]
          · rw [pow_succ' q,pow_succ' p,Perm.mul_apply,Perm.mul_apply,ih (by omega) (by omega)]
            change p (Equiv.swap a b ((p^j) b)) = _
            rw [Equiv.swap_apply_of_ne_of_ne (neA j) (firstB _ (by omega) (by omega))]
      exact ⟨s,by simpa using (walk s sb.1 (by omega)).trans sb.2⟩)
end

#print axioms split_cycle
#print axioms switch_toggle
end AK3.SSeven.FreeCap.Switch
