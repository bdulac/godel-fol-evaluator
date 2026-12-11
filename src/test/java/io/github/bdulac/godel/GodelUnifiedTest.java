package io.github.bdulac.godel;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.IOException;
import java.util.Map;
import java.util.Set;
import org.junit.jupiter.api.Test;
import org.tweetyproject.commons.ParserException;
import org.tweetyproject.logics.commons.syntax.Constant;
import org.tweetyproject.logics.commons.syntax.Predicate;
import org.tweetyproject.logics.fol.parser.FolParser;
import org.tweetyproject.logics.fol.syntax.FolAtom;
import org.tweetyproject.logics.fol.syntax.FolFormula;
import org.tweetyproject.logics.fol.syntax.FolSignature;

class GodelUnifiedTest {

    private static FolSignature baseSignature() {
	FolSignature sig = new FolSignature();
	sig.add(new Predicate("a", 0));
	sig.add(new Predicate("b", 0));
	sig.add(new Predicate("p", 1));
	sig.add(new Constant("d1"));
	sig.add(new Constant("d2"));
	return sig;
    }

    private static FolFormula parse(FolSignature sig, String src) 
	    throws ParserException, IOException
	     {
	FolParser parser = new FolParser();
	parser.setSignature(sig);
	return (FolFormula) parser.parseFormula(src);
    }

    @Test
    void target1_continuousModelEvaluationInUnitInterval() 
	    throws ParserException, IOException {
	FolSignature sig = baseSignature();
	Set<Constant> domain = Set.of(new Constant("d1"), new Constant("d2"));
	FolFormula formula = parse(sig, "forall X: (p(X) => a)");

	Map<FolAtom, Double> model = Map.of(
		new FolAtom(new Predicate("p", 1), new Constant("d1")), 0.4,
		new FolAtom(new Predicate("p", 1), new Constant("d2")), 0.8,
		new FolAtom(new Predicate("a", 0)), 0.6);

	// p(d1)=>a is 1.0 (0.4 <= 0.6); p(d2)=>a is 0.6 (0.8 > 0.6) -> inf =
	// 0.6
	double val = new GodelEvaluator<>(GodelEvaluator.G_INFINITY, domain,
		model).evaluate(formula);
	assertEquals(0.6, val, 1e-12);
    }

    @Test
    void target2_godel1932HierarchyG2vsG3() 
	    throws ParserException, IOException {
	FolSignature sig = baseSignature();
	Set<Constant> domain = Set.of(new Constant("d1"));

	// Excluded middle: valid in G_2 (classical), fails in G_3 (and
	// G_infinity)
	FolFormula lem = parse(sig, "a || !a");
	assertTrue(GodelValidityChecker.checkValidityInGn(lem, domain, 2)
		.isEmpty());
	assertTrue(GodelValidityChecker.checkValidityInGn(lem, domain, 3)
		.isPresent());
	assertTrue(GodelValidityChecker.checkValidityInGInfinity(lem, domain)
		.isPresent());

	// Dummett's prelinearity axiom: valid in every G_n and in G_infinity
	FolFormula prelinearity = parse(sig, "(a => b) || (b => a)");
	assertTrue(GodelValidityChecker
		.checkValidityInGn(prelinearity, domain, 3).isEmpty());
	assertTrue(GodelValidityChecker
		.checkValidityInGInfinity(prelinearity, domain).isEmpty());
    }

    @Test
    void target3_firstOrderGodelQuantifierLaws()
	    throws ParserException, IOException {
	FolSignature sig = baseSignature();
	sig.add(new Predicate("q", 1));
	Set<Constant> domain = Set.of(new Constant("d1"), new Constant("d2"));

	// Constant domain axiom: valid in First-Order Gödel Logic G_forall
	FolFormula constantDomain = parse(sig,
		"(forall X: (a || p(X))) => (a || (forall X: (p(X))))");
	assertTrue(GodelValidityChecker
		.checkValidityInGInfinity(constantDomain, domain).isEmpty());

	// Valid finite-domain Gödel negation shift: !(forall X: p(X)) => exists
	// X: !p(X)
	FolFormula validNegationShift = parse(
		sig,
		"!(forall X: (p(X))) => (exists X: (!p(X)))");
	assertTrue(GodelValidityChecker
		.checkValidityInGInfinity(validNegationShift, domain)
		.isEmpty());

	// Invalid quantifier-implication shift in G_forall (fails in G_3:
	// p(d1)=1, p(d2)=2, q(d1)=0, q(d2)=1)
	FolFormula invalidShift = 
		parse(
		sig,
		"((forall X: (p(X))) => (exists X: (q(X)))) => (forall X: (p(X) => q(X)))");
	assertTrue(GodelValidityChecker
		.checkValidityInGInfinity(invalidShift, domain).isPresent());
    }
    
    @Test
    void target4_conjunctionAndResiduationLaws() throws ParserException, IOException {
        FolSignature sig = baseSignature();
        sig.add(new Predicate("c", 0));
        Set<Constant> domain = Set.of(new Constant("d1"), new Constant("d2"));

	// 1. Residuation (Currying) law: ((a && b) => c) <=> (a => (b => c)) —
	// valid in G_infinity
	FolFormula residuation = parse(sig,
		"((a && b) => c) <=> (a => (b => c))");
	assertTrue(GodelValidityChecker
		.checkValidityInGInfinity(residuation, domain).isEmpty());

	// 2. Idempotence of Gödel t-norm (min): a => (a && a) — valid in
	// G_infinity
	FolFormula idempotence = parse(sig, "a => (a && a)");
	assertTrue(GodelValidityChecker
		.checkValidityInGInfinity(idempotence, domain).isEmpty());

        // 3. Quantifier distribution over conjunction: (forall X: (p(X) && a)) <=> ((forall X: p(X)) && a)
	FolFormula forallConj = parse(sig,
		"(forall X: (p(X) && a)) <=> ((forall X: (p(X))) && a)");
	assertTrue(GodelValidityChecker
		.checkValidityInGInfinity(forallConj, domain).isEmpty());
    }
}
