# Extend the 66-action congruence by the complete degree-31 triple family.
Read(ReplacedString(INPUT_FILENAME(),"check_cubic_degree31_triples.g","check_cubic_root_triples.g"));;

AK3CubicDegree31Triples := function(file,prior)
  local check,k3,s,asPoly,fieldPoly,K,basis,t,roots,family,acts,one,zero,
        read,law,signed,modulus,numerator,previous,previousNumerator,known,minData,
        fieldEval,encoded,prod,a,data,n,values,h,zz,oldValue,first,
        lo,factors,residue,parities,passes,combined,lift,delta,canonical,pos,i;
  check:=AK3CubicShiftCheck; k3:=GF(3); s:=Indeterminate(k3);
  asPoly:=v->UnivariatePolynomial(k3,List(v,n->n*One(k3)),IndeterminateNumberOfUnivariateRationalFunction(s));
  fieldPoly:=s^31-s^30-s^29+s^28-s^27-s^23+s^19-s^18+s^16-s^13+s^12+s^10+s^9+s^8-s^6-s^5-s^4+s^3+s+One(k3);
  check(IsIrreducibleRingElement(fieldPoly),"degree-31 field");
  K:=AlgebraicExtension(k3,fieldPoly); t:=RootOfDefiningPolynomial(K); basis:=Basis(K); one:=One(K); zero:=Zero(K);
  roots:=List([0..30],i->t^(3^i)); check(Length(Set(roots))=31,"31 distinct roots");
  family:=AK3CubicPathOrbitActions(K,roots); acts:=family.actions;
  check(Length(acts)=145 and Length(Combinations([1..31],3))=4495,"145 orbits on 4495 triples");
  read:=name->Filtered(StringFile(ReplacedString(file,"check_cubic_degree31_triples.g",name)),c->not c in " \t\r\n");
  law:=List(read("cubic_shift_modulus6135.txt"),c->Position("012",c)-1);
  signed:=List(read("cubic_shift_radius3067.txt"),c->Position("-01234",c)-2);
  lo:=-3067;
  check(Length(signed)=6135 and Length(law)=6136 and law[1]<>0 and Last(law)=1,"stored dimensions");
  modulus:=asPoly(law); numerator:=asPoly(signed);
  previous:=asPoly(prior.modulus); previousNumerator:=asPoly(prior.signed); prod:=previous;
  combined:=(s^(prior.low-lo)*previousNumerator) mod previous;
  check((numerator-s^(prior.low-lo)*previousNumerator) mod previous=Zero(s),"all previous 66 actions");
  # Determine each minimal polynomial directly from consecutive field powers;
  # keep those powers as a basis for fast independent evaluation of remainders.
  known:=NewDictionary(t,true);
  minData:=function(beta)
    local answer,powers,v,j,table,relation,poly;
    answer:=LookupDictionary(known,beta); if answer<>fail then return answer; fi;
    powers:=[]; v:=one;
    for j in [1..31] do Add(powers,v); v:=v*beta; od;
    table:=List(powers,x->Coefficients(basis,x));
    check(RankMat(table)=31,"degree of an eigenvalue");
    relation:=SolutionMat(table,Coefficients(basis,v));
    poly:=s^31-asPoly(List(relation,IntFFE));
    check(IsIrreducibleRingElement(poly),"irreducible minimal polynomial");
    answer:=rec(poly:=poly,powers:=powers,table:=table); AddDictionary(known,beta,answer);
    return answer;
  end;
  fieldEval:=function(P,beta)
    local item,coefficients;
    item:=minData(beta); coefficients:=CoefficientsOfUnivariatePolynomial(P mod item.poly);
    return Sum([1..Length(coefficients)],i->IntFFE(coefficients[i])*item.powers[i],zero);
  end;
  encoded:=v->Sum([1..31],i->IntFFE(Coefficients(basis,v)[i])*3^(i-1));
  for a in acts do
    data:=minData(a.gamma); n:=data.poly;
    check(IsOne(Gcd(prod,n)),"the new top eigencoordinate adds 31 independent conditions");
    # Reconstruct the unique numerator one irreducible factor at a time.
    delta:=(a.required*a.gamma^(-lo)-fieldEval(combined,a.gamma))/fieldEval(prod,a.gamma);
    lift:=SolutionMat(data.table,Coefficients(basis,delta));
    combined:=combined+prod*asPoly(List(lift,IntFFE)); prod:=prod*n;
    check(fieldEval(numerator,a.gamma)*a.gamma^lo=a.required,"top eigencoordinate");
    values:=List([1..5],i->a.source[i]*fieldEval(numerator,a.betas[i])*a.betas[i]^lo);
    h:=values*a.invertChange;
    zz:=(One(a.y)+family.embed(h))*a.z;
    check(zz*a.r=a.e*zz,"full degree-31 endpoint matrices");
    check(ForAll([1..5],i->IsZero(a.source[i]*fieldEval(modulus,a.betas[i]))),
          "modulus annihilates the full discrepancy");
  od;
  check(prod=modulus and Degree(modulus)=6135,"product of all coprime moduli");
  check(combined=numerator,"CRT reconstruction of the stored numerator");
  canonical:=List([0..Degree(modulus)-1],i->0);
  values:=CoefficientsOfUnivariatePolynomial(combined);
  for i in [1..Length(values)] do canonical[i]:=[0,1,-1][IntFFE(values[i])+1]; od;
  for residue in [0..3] do
    pos:=Filtered([1..Length(canonical)],i->(i+lo-1) mod 4=residue);
    if Sum(canonical{pos}) mod 2<>[1,1,1,0][residue+1] then canonical[residue-lo+1]:=canonical[residue-lo+1]+3; fi;
  od;
  check(canonical=signed,"signed reconstruction including all parity adjustments");
  first:=acts[1]; oldValue:=fieldEval(previousNumerator,first.gamma)*first.gamma^prior.low;
  check(encoded(first.required)=300473104019229 and encoded(oldValue)=537794872213460,
        "the radius-820 word fails the first degree-31 triple");
  factors:=Filtered(List([1..Length(signed)],i->[lo+i-1,signed[i]]),v->v[2]<>0);
  check(Length(factors)=4092 and signed[1] mod 3<>0,"support and essential left endpoint");
  parities:=List([0..3],residue->Sum(Filtered(factors,p->p[1] mod 4=residue),p->p[2],0) mod 2);
  check(parities=[1,1,1,0],"180-point parity");
  passes:=AK3CubicLaurentTest(law,signed,lo);
  check(passes(factors) and not passes(prior.factors),"combined Laurent test");
  Print("degree-31 triple rejects radius 820; 145 orbits, 4495 triples; ",
        "211 actions, modulus degree 6135, minimum radius 3067, 4092 nonzero factors\n");
  return rec(signed:=signed,low:=lo,modulus:=law,factors:=factors,passesMatrices:=passes);
end;;
AK3CubicDegree31Result:=AK3CubicDegree31Triples(INPUT_FILENAME(),AK3CubicTripleResult);;
