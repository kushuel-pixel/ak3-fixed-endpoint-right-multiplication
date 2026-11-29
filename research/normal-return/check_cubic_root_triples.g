# Exact Laurent-polynomial test for the original 26 actions and one
# two-path action from every Frobenius orbit of triples of distinct roots.
Read(ReplacedString(INPUT_FILENAME(),"check_cubic_root_triples.g","check_cubic_shift_frontier.g"));;

# Test sparse integer powers using the checked monic modulus and numerator.
# The Horner gaps are nonnegative; only the final common shift can be negative.
AK3CubicLaurentTest := function(law,counts,low)
  local k3,s,poly,M,C,sinv;
  k3:=GF(3); s:=Indeterminate(k3);
  poly:=v->UnivariatePolynomial(k3,List(v,n->n*One(k3)),IndeterminateNumberOfUnivariateRationalFunction(s));
  M:=poly(law); C:=poly(counts);
  sinv:=-Quotient((M-law[1]*One(k3)),s)/(law[1]*One(k3));
  AK3CubicShiftCheck((s*sinv) mod M=One(M),"inverse of the Laurent variable");
  return function(factors)
    local terms,v,k,p,exponent;
    if IsEmpty(factors) then return IsZero(C); fi;
    terms:=ShallowCopy(factors); Sort(terms,function(a,b) return a[1]>b[1]; end);
    k:=terms[1][1]; v:=Zero(s);
    for p in terms do
      v:=(v*PowerMod(s,k-p[1],M)+p[2]*One(k3)) mod M; k:=p[1];
    od;
    exponent:=k-low;
    if exponent<0 then v:=v*PowerMod(sinv,-exponent,M);
    else v:=v*PowerMod(s,exponent,M); fi;
    return v mod M=C;
  end;
end;;

# For each orbit of unordered triples use the paths (a,b,c) and (a,c,b)
# from its lexicographically first representative. All its Frobenius images
# impose the same conjugacy test on an integer word.
AK3CubicPathOrbitActions := function(K,roots)
  local check,one,frob,triples,seen,acts,identity,places,units,coords,embed,
        conjugation,words,make,c,orb,rep;
  check:=AK3CubicShiftCheck; one:=One(K);
  frob := List(roots,a->Position(roots,a^3));
  triples := Combinations([1..Length(roots)],3); seen := []; acts := [];
  identity := IdentityMat(6,K); places := [[1,3],[2,6],[1,5],[4,6],[1,6]];
  units := List(places,function(ij)
    local m; m := NullMat(6,6,K); m[ij[1]][ij[2]] := one; return m;
  end);
  coords := b -> List(places,ij -> b[ij[1]][ij[2]]);
  embed := v -> Sum([1..5],i->v[i]*units[i]);
  check(ForAll(units,b->ForAll(units,d->IsZero(b*d))),"square-zero translations");
  conjugation := function(g)
    local imgs; imgs := List(units,b->g*b*g^-1);
    check(ForAll(imgs,b->embed(coords(b))=b),"invariant translation space");
    return List(imgs,coords);
  end;
  words := function(x,y)
    local r,e,a,f,z;
    r := x^2*y^-5*x^-1*y^5; e := x^2*y^-1*x^-1*y;
    a := x*r*x^-1*r^-1; f := x^-1*y^3*x*y^-4; z := x^-5*y^-4*x^29;
    return rec(m:=f*r^6*y*a^2*y^-1*a,a:=a,r:=r,e:=e,z:=z,d:=z*r*z^-1*e^-1);
  end;
  make := function(abc)
    local a,b,c,x,u,p,j,m,u1,m1,slope,w,B,E,D,H,I5,ell,gamma,raw;
    a:=roots[abc[1]]; b:=roots[abc[2]]; c:=roots[abc[3]];
    x:=DiagonalMat([a*b*c,b*c,c,b*c,b,one]); u:=List(identity,ShallowCopy);
    u[1][2]:=one; u[2][3]:=one; u[3][6]:=one;
    u[1][4]:=-one; u[4][5]:=one; u[5][6]:=one;
    for p in [places{[1..4]},[places[5]]] do
      m:=words(x,u*x^6).m; u1:=List(u,ShallowCopy);
      for j in p do u1[j[1]][j[2]]:=u1[j[1]][j[2]]+one; od;
      m1:=words(x,u1*x^6).m;
      for j in p do
        slope:=m1[j[1]][j[2]]-m[j[1]][j[2]];
        check(not IsZero(slope),"nonzero slope for upper triangular entry");
        u[j[1]][j[2]]:=u[j[1]][j[2]]-m[j[1]][j[2]]/slope;
      od;
    od;
    w:=words(x,u*x^6); w.y:=u*x^6;
    check(IsOne(w.m) and IsOne(w.a^3),"relations of Q");
    B:=conjugation(w.y); E:=conjugation(w.e); I5:=IdentityMat(5,K);
    D:=coords(w.d-identity); check(embed(D)=w.d-identity,"D lies in V");
    check(RankMat(E-I5)=5,"unique solution for conjugating translation");
    H:=SolutionMat(E-I5,D); check(H*(E-I5)=D,"target translation");
    gamma:=(a*b*c)^6;
    # In these five coordinates the only off-diagonal entries of B are in
    # its last column. Verify a full right eigenbasis, including its last vector.
    ell:=First(NullspaceMat(TransposedMat(B-gamma*I5)),v->not IsZero(D*v));
    check(ell<>fail and not IsZero(ell[5]),"active top eigencoordinate");
    raw:=List([1..4],i->I5[i]); Add(raw,ell);
    w.change:=TransposedMat(raw); w.invertChange:=w.change^-1;
    w.betas:=List([1..4],i->B[i][i]); Add(w.betas,gamma);
    check(B*w.change=w.change*DiagonalMat(w.betas),"all five eigencoordinates");
    w.source:=D*w.change; w.goal:=H*w.change;
    w.gamma:=gamma; w.required:=w.goal[5]/w.source[5];
    return w;
  end;
  for c in triples do
    if not c in seen then
      orb:=[]; rep:=c;
      repeat
        Add(orb,rep); rep:=Set(List(rep,i->frob[i]));
      until rep=c;
      check(Length(orb)=DegreeOverPrimeField(K) and Intersection(seen,orb)=[],"disjoint full Frobenius orbit");
      Append(seen,orb); Add(acts,make(c));
    fi;
  od;
  check(Set(seen)=triples,"complete coverage of root triples");
  return rec(actions:=acts,embed:=embed);
end;;

AK3CubicTripleScan := function(file)
  local check,k3,s,K,t,F,basis,one,enc,unpack,quadratic,roots,family,
    identity,embed,acts,
    low,high,system,rows,target,action,step,j,window,rank,signed,factors,i,
    sol,law,residue,pos,radius,inside,aug,unit,sep,eval,
    filename,oldCounts,separate,zz,terminal,A,applyPoly,stored,passes,oldFactors,perturb;
  check := AK3CubicShiftCheck; k3 := GF(3); s := Indeterminate(k3);
  F := s^14-s^13-s^11-s^8+s^7-s^6+s^5-s^2+One(k3);
  check(IsIrreducibleRingElement(F),"degree-14 field");
  K := AlgebraicExtension(k3,F); t := RootOfDefiningPolynomial(K); basis := Basis(K);
  one := One(K);
  enc := a -> Sum([1..14],i -> IntFFE(Coefficients(basis,a)[i])*3^(i-1));
  unpack := n -> Sum([0..13],i -> (QuoInt(n,3^i) mod 3)*t^i);
  quadratic := unpack(1158831);
  check(quadratic^2+quadratic=one and quadratic^3<>quadratic,"quadratic roots");
  roots := Concatenation(List([0..13],i->t^(3^i)),[quadratic,quadratic^3]);
  check(Length(Set(roots))=16,"distinct roots");
  family:=AK3CubicPathOrbitActions(K,roots);
  acts:=family.actions; embed:=family.embed; identity:=One(acts[1].y);
  check(Length(acts)=40,"40 orbits on 560 triples");
  filename:=ReplacedString(file,"check_cubic_root_triples.g","cubic_shift_radius547.txt");
  oldCounts:=List(Filtered(StringFile(filename),c->not c in " \t\r\n"),c->Position("-01234",c)-2);
  # The second representative uses (t,t³,t²⁷) and (t,t²⁷,t³).
  separate:=acts[2]; zz:=separate.y^-547;
  for j in oldCounts do zz:=zz*separate.d^j*separate.y; od;
  zz:=zz*separate.y^(547-Length(oldCounts))*separate.z;
  terminal:=[enc((zz*separate.r)[1][6]),enc((separate.e*zz)[1][6])];
  check(terminal=[1042508,145207],"735-factor word, direct ordered multiplication");

  # One column for each index, with ground-field coordinates in the rows of GAP's matrix.
  low:=-820; high:=819; system:=AK3CubicShiftSystem(low,high+1);
  rows:=system.rows; target:=system.target;
  for action in acts do
    step:=action.gamma^low;
    for j in [1..Length(rows)] do
      Append(rows[j],Coefficients(basis,step)); step:=step*action.gamma;
    od;
    Append(target,Coefficients(basis,action.required));
  od;
  for j in rows do ConvertToVectorRep(j,3); od;
  ConvertToVectorRep(target,3); window:=rows{[1..high-low+1]}; rank:=RankMat(window);
  check(rank=1640,"1640 consecutive independent columns");
  sol:=SolutionMat(window,target);
  check(sol<>fail and sol*window=target,"simultaneous boundary solution");
  signed:=List(sol,a->[0,1,-1][IntFFE(a)+1]);
  for residue in [0..3] do
    pos:=Filtered([1..Length(signed)],j->(low+j-1) mod 4=residue);
    if Sum(signed{pos}) mod 2<>[1,1,1,0][residue+1] then signed[residue-low+1]:=signed[residue-low+1]+3; fi;
    check(Sum(signed{pos}) mod 2=[1,1,1,0][residue+1],"180-point parity");
  od;
  factors:=Filtered(List([1..Length(signed)],i->[low+i-1,signed[i]]),p->p[2]<>0);
  radius:=Maximum(List(factors,p->AbsInt(p[1])));
  inside:=rows{List([1-radius..radius-1],i->i-low+1)};
  aug:=Concatenation(inside,[target]); unit:=List(aug,v->Zero(k3)); unit[Length(unit)]:=One(k3);
  sep:=SolutionMat(TransposedMat(aug),unit);
  check(sep<>fail and ForAll(inside,v->IsZero(v*sep)) and target*sep=One(k3),"interior dual separator");

  # A monic annihilator from the first dependent column. Its constant term
  # is a unit, so it also gives a congruence for negative powers of s.
  sol:=SolutionMat(window,Last(rows));
  check(sol<>fail and sol*window=Last(rows),"recurrence for consecutive columns");
  law:=Concatenation(List(sol,x->IntFFE(-x)),[1]); check(law[1]<>0,"invertible constant term");
  eval:=function(coeffs,b,k)
    local val,i; val:=Zero(b);
    for i in Reversed([1..Length(coeffs)]) do val:=val*b+coeffs[i]*One(b); od;
    return b^k*val;
  end;
  applyPoly:=function(w,coeffs,k)
    local values; values:=List([1..5],i->w.source[i]*eval(coeffs,w.betas[i],k));
    return values*w.invertChange;
  end;
  AK3CubicCheckReadings(system.actions,signed,low);
  check(ForAll(system.actions,w->IsZero(eval(law,w.beta,0))),"annihilator in original 26 actions");
  for A in acts do
    check(IsZero(applyPoly(A,law,0)),"annihilator on all coordinates of D");
    zz:=(identity+embed(applyPoly(A,signed,low)))*A.z;
    check(zz*A.r=A.e*zz,"all entries of the new endpoint matrices");
  od;
  stored:=name->Filtered(StringFile(ReplacedString(file,"check_cubic_root_triples.g",name)),c->not c in " \t\r\n");
  check(stored("cubic_shift_radius820.txt")=List(signed,n->"-01234"[n+2]),"exact signed boundary word");
  check(stored("cubic_shift_modulus1640.txt")=List(law,n->"012"[n+1]),"exact monic modulus");
  passes:=AK3CubicLaurentTest(law,signed,low);
  oldFactors:=List([1..Length(oldCounts)],i->[i-1-547,oldCounts[i]]);
  perturb:=List([1..Length(law)],i->[i-1-10000,law[i]]);
  check(passes(factors) and not passes(oldFactors) and not passes([])
    and passes(Concatenation(Reversed(factors),perturb)),"Laurent test including a negative shifted modulus");
  Print("735-factor entries ",terminal,"; 40 orbits, 560 triples, 66 actions, rank ",rank,
        ", minimum radius ",radius,", nonzero factors ",Length(factors),"\n");
  Print("27th/28th scalar values ",enc(acts[1].required)," ",enc(acts[2].required),
      " vs ",enc(eval(oldCounts,acts[2].gamma,-547)),"\n");
  return rec(signed:=signed,low:=low,factors:=factors,radius:=radius,modulus:=law,separator:=sep,passesMatrices:=passes);
end;;
AK3CubicTripleResult:=AK3CubicTripleScan(INPUT_FILENAME());;
