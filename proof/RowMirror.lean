import LiteralMirrorTable

namespace AK3.SSeven.FreeCap.LiteralMirror
open Equiv SewnCount Scaffold CoeffErasure Surgery

theorem row_sign {ds : List Cell} (f : FaceId ds) (h : f.val<ds.length)
    (i : Sheet) (k : ds[f.val].kind=some i) :
    Anchored.rowWord f=faceWord i ds[f.val].sign := by
  rw [Anchored.row_word,dite_eq_left h]
  cases g : ds[f.val].sign <;> simp [signed,g,k,faceWord,FreeGroup.invRev_invRev]

theorem width {ds : List Cell} (f : FaceId ds) :
    (Anchored.rowWord f).length=((Blocks ds)[f.val]).length := by
  simp [Anchored.rowWord,letters]

def atSlot {ds : List Cell} (f : FaceId ds) (j : Nat) : Slot f :=
  ⟨j % ((Blocks ds)[f.val]).length,Nat.mod_lt _ (face_nonempty f)⟩

theorem physical_read {ds : List Cell} (f : FaceId ds) (j : Nat) :
    Anchored.read ⟨f,atSlot f j⟩=letter (Anchored.rowWord f) j := by
  rw [Anchored.slot_read]
  unfold letter
  rw [List.getElem?_eq_getElem (by rw [width]; exact Nat.mod_lt _ (face_nonempty f))]
  simp [atSlot,width]

theorem physical_slot {ds : List Cell} (f : FaceId ds) (a : Slot f) :
    atSlot f a.val=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)

def reverseSlot {ds : List Cell} (f g : FaceId ds) (u : Slot f) : Slot g :=
  atSlot g (indexBack (Anchored.rowWord f) u.val)

abbrev afterMass {ds : List Cell} (f : FaceId ds) (u : Slot f) : ZMod 5 :=
  wordResidue (afterTape (Anchored.rowWord f) u.val)

abbrev beforeMass {ds : List Cell} (f : FaceId ds) (u : Slot f) : ZMod 5 :=
  wordResidue (beforeTape (Anchored.rowWord f) u.val)

/-- Exact original inner relator faces with opposite signs are matched
at the literal reversed slot. Both wrapped corner masses are opposite,
even when one of the two corners crosses index zero. -/
theorem actual_mirror_corners {ds : List Cell} (f g : FaceId ds) (i : Sheet) (s : Bool)
    (hf : Anchored.rowWord f=faceWord i s)
    (hg : Anchored.rowWord g=faceWord i (!s))
    (u : Slot f) (st : Anchored.stable ⟨f,u⟩) :
    let v := reverseSlot f g u
    Anchored.read ⟨g,v⟩=reflected (Anchored.read ⟨f,u⟩) ∧
    Anchored.stable ⟨g,v⟩ ∧
    afterMass f u= -beforeMass g v ∧ beforeMass f u= -afterMass g v := by
  have hrd : Anchored.read ⟨f,u⟩=letter (faceWord i s) u.val := by
    rw [←hf,←physical_read,physical_slot]
  have ord : isT (letter (faceWord i s) u.val)=true := by
    change (Anchored.read ⟨f,u⟩).1=1 at st
    simp [←hrd,isT,st]
  have hi : u.val<(faceWord i s).length := by rw [←hf,width]; exact u.isLt
  have chk := List.all_eq_true.mp (all_literal_mirror i s) u.val (List.mem_range.mpr hi)
  have hb : indexBack (faceWord i s) u.val < (faceWord i (!s)).length := by
    rw [switch_face,FreeGroup.invRev_length]
    unfold indexBack
    omega
  have hv : (reverseSlot f g u).val=indexBack (faceWord i s) u.val := by
    unfold reverseSlot atSlot
    change indexBack (Anchored.rowWord f) u.val % ((Blocks ds)[g.val]).length = _
    rw [hf,←width g,hg,Nat.mod_eq_of_lt hb]
  obtain ⟨r,_,_,a,b⟩ := mirror_entry i s u.val hi ord
  have rr : Anchored.read ⟨g,reverseSlot f g u⟩=reflected (Anchored.read ⟨f,u⟩) := by
    rw [←physical_slot g (reverseSlot f g u),physical_read,hv,hg,hrd]
    exact r
  refine ⟨rr,?_,?_,?_⟩
  · unfold Anchored.stable at st ⊢
    rw [rr]
    exact st
  · simpa only [afterMass,beforeMass,hf,hg,hv] using a
  · simpa only [afterMass,beforeMass,hf,hg,hv] using b

#print axioms row_sign
#print axioms actual_mirror_corners
end AK3.SSeven.FreeCap.LiteralMirror
