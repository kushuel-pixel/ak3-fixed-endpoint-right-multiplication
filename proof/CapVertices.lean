import ClosedCap

namespace AK3.SSeven.FreeCap.Vertex

abbrev Edges := List (Nat × Nat)
abbrev Corner (n : Nat) := Fin (n+1)

inductive Link (n : Nat) (ps : Edges) : Corner n → Corner n → Prop
  | seam (a b) : a.val = 0 → b.val = n → Link n ps a b
  | left (p) : p ∈ ps → ∀ a b, a.val=p.1 → b.val=p.2+1 → Link n ps a b
  | right (p) : p ∈ ps → ∀ a b, a.val=p.1+1 → b.val=p.2 → Link n ps a b

abbrev Vertices (n : Nat) (ps : Edges) := Quot (Link n ps)

def shift (k i : Nat) : Nat := if i<k then i else i+2
def insert (k : Nat) (ps : Edges) : Edges :=
  (k,k+1) :: ps.map (fun p => (shift k p.1,shift k p.2))

def imageIdx (k i : Nat) := if i≤k then i else i-2

def fold {n : Nat} (k : Nat) (a : Corner (n+2)) : Option (Corner n) :=
  if a.val=k+1 then none else
    if h : imageIdx k a.val < n+1 then some ⟨imageIdx k a.val,h⟩ else none

theorem fold_val {n k j : Nat} {a : Corner (n+2)}
    (hm : a.val ≠ k+1) (hi : imageIdx k a.val=j) (hj : j<n+1) :
    fold k a = some ⟨j,hj⟩ := by
  simp [fold,hm,hi,hj]

theorem index_of_fold {n k : Nat} {a : Corner (n+2)} {b : Corner n}
    (h : fold k a=some b) : a.val ≠ k+1 ∧ imageIdx k a.val=b.val := by
  unfold fold at h
  split at h
  · contradiction
  · rename_i hn
    split at h
    · exact ⟨hn,congrArg Fin.val (Option.some.inj h)⟩
    · contradiction

def pick {n : Nat} (k : Nat) (a : Corner n) : Corner (n+2) :=
  ⟨if a.val≤k then a.val else a.val+2,by have h := a.isLt; split <;> omega⟩

def middle {n k : Nat} (hk : k≤n) : Corner (n+2) := ⟨k+1,by omega⟩

theorem fold_pick {n : Nat} (k : Nat) (a : Corner n) : fold k (pick k a) = some a := by
  apply fold_val _ _ a.isLt
  · simp only [pick]; split <;> omega
  · simp only [pick,imageIdx]; split_ifs <;> omega

theorem fold_middle {n k : Nat} (hk : k≤n) : fold k (middle hk)=none := by simp [fold,middle]

theorem fold_none {n k : Nat} (hk : k≤n) {a : Corner (n+2)} (h : fold k a = none) :
    a.val=k+1 := by
  unfold fold at h
  split at h
  · assumption
  · rename_i hn
    split at h
    · contradiction
    · rename_i hi
      have ha := a.isLt
      unfold imageIdx at hi
      split at hi <;> omega

theorem fold_at_shift {n k i : Nat} {a : Corner (n+2)} (hi : i≤n)
    (h : a.val=shift k i) : fold k a = some ⟨i,by omega⟩ := by
  apply fold_val
  · simp only [shift] at h; split at h <;> omega
  · simp only [imageIdx,shift] at *
    split at h <;> split <;> omega

theorem fold_after_shift {n k i : Nat} {a : Corner (n+2)} (hi : i<n)
    (h : a.val=shift k i+1) : fold k a = some ⟨i+1,by omega⟩ := by
  apply fold_val
  · simp only [shift] at h; split at h <;> omega
  · simp only [imageIdx,shift] at *
    split at h <;> split <;> omega

theorem fold_zero {n k : Nat} {a : Corner (n+2)} (h : a.val=0) :
    fold k a = some ⟨0,by omega⟩ := by simp [fold,imageIdx,h]

theorem fold_last {n k : Nat} {a : Corner (n+2)} (hk : k≤n) (h : a.val=n+2) :
    fold k a = some ⟨n,by omega⟩ := by
  apply fold_val
  · omega
  · unfold imageIdx; split <;> omega

def Valid (n : Nat) (ps : Edges) : Prop := ∀ p ∈ ps, p.1<p.2 ∧ p.2<n

theorem insert_valid {n k : Nat} {ps : Edges} (hk : k≤n) (hp : Valid n ps) :
    Valid (n+2) (insert k ps) := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · change k < k+1 ∧ k+1 < n+2
    omega
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have e := hp q hq
    simp only [shift]
    split_ifs <;> omega

def foldV {n : Nat} {ps : Edges} (k : Nat) (a : Corner (n+2)) :
    Option (Vertices n ps) := (fold k a).map (Quot.mk _)

theorem respects {n k : Nat} {ps : Edges} (hk : k≤n) (hp : Valid n ps)
    {a b : Corner (n+2)} (h : Link (n+2) (insert k ps) a b) :
    foldV (ps := ps) k a = foldV k b := by
  cases h with
  | seam _ _ ea eb =>
    simp only [foldV,fold_zero ea,fold_last hk eb,Option.map_some]
    exact congrArg some (Quot.sound (.seam _ _ rfl rfl))
  | left p mem _ _ ea eb =>
    rcases List.mem_cons.mp mem with rfl | mem
    · change a.val=k at ea
      change b.val=k+2 at eb
      have ea' : fold k a = some (⟨k,by omega⟩ : Corner n) := by
        apply fold_val
        · omega
        · simp [imageIdx,ea]
      have eb' : fold k b = some (⟨k,by omega⟩ : Corner n) := by
        apply fold_val
        · omega
        · unfold imageIdx; split <;> omega
      simp [foldV,ea',eb']
    · obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
      have hq := hp q m
      have ha := fold_at_shift (k:=k) (i:=q.1) (n:=n) (by omega) ea
      have hb := fold_after_shift (k:=k) (i:=q.2) hq.2 eb
      simp only [foldV,ha,hb,Option.map_some]
      exact congrArg some (Quot.sound (.left q m _ _ rfl rfl))
  | right p mem _ _ ea eb =>
    rcases List.mem_cons.mp mem with rfl | mem
    · change a.val=k+1 at ea
      change b.val=k+1 at eb
      simp [foldV,fold,ea,eb]
    · obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
      have hq := hp q m
      have ha := fold_after_shift (k:=k) (i:=q.1) (n:=n) (by omega) ea
      have hb := fold_at_shift (k:=k) (i:=q.2) (by omega) eb
      simp only [foldV,ha,hb,Option.map_some]
      exact congrArg some (Quot.sound (.right q m _ _ rfl rfl))

def descend {n k : Nat} {ps : Edges} (hk : k≤n) (hp : Valid n ps) :
    Vertices (n+2) (insert k ps) → Option (Vertices n ps) :=
  Quot.lift (foldV k) (fun _ _ => respects hk hp)

#print axioms respects
end AK3.SSeven.FreeCap.Vertex
