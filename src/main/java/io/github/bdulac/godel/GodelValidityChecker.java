package io.github.bdulac.godel;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.tweetyproject.logics.commons.syntax.Constant;
import org.tweetyproject.logics.commons.syntax.Predicate;
import org.tweetyproject.logics.commons.syntax.RelationalFormula;
import org.tweetyproject.logics.commons.syntax.interfaces.Term;
import org.tweetyproject.logics.fol.syntax.Conjunction;
import org.tweetyproject.logics.fol.syntax.Contradiction;
import org.tweetyproject.logics.fol.syntax.Disjunction;
import org.tweetyproject.logics.fol.syntax.Equivalence;
import org.tweetyproject.logics.fol.syntax.ExistsQuantifiedFormula;
import org.tweetyproject.logics.fol.syntax.FolAtom;
import org.tweetyproject.logics.fol.syntax.FolFormula;
import org.tweetyproject.logics.fol.syntax.ForallQuantifiedFormula;
import org.tweetyproject.logics.fol.syntax.Implication;
import org.tweetyproject.logics.fol.syntax.Negation;
import org.tweetyproject.logics.fol.syntax.Tautology;

public final class GodelValidityChecker {

    public record Countermodel(int matrixSizeN,
	    Map<FolAtom, Integer> assignment, int evaluatedValue) {
    }

    /**
     * Checks whether {@code formula} is valid in G_n over {@code domain}.
     * Returns empty if valid (evaluates to n-1 under all interpretations), or a
     * countermodel otherwise.
     */
    public static Optional<Countermodel> checkValidityInGn(FolFormula formula,
	    Set<Constant> domain, int n) {
	List<FolAtom> groundAtoms = collectGroundAtoms(formula, domain);
	var algebra = GodelEvaluator.gFinite(n);
	int m = groundAtoms.size();
	int[] tuple = new int[m];

	while (true) {
	    Map<FolAtom, Integer> assignment = new HashMap<>(m * 2);
	    for (int i = 0; i < m; i++) {
		assignment.put(groundAtoms.get(i), tuple[i]);
	    }
	    int result = new GodelEvaluator<>(algebra, domain, assignment)
		    .evaluate(formula);
	    if (result != algebra.top()) {
		return Optional.of(
			new Countermodel(n, Map.copyOf(assignment), result));
	    }
	    if (!nextTuple(tuple, n))
		break;
	}
	return Optional.empty();
    }

    /**
     * Checks whether {@code formula} is valid in G_infinity ([0,1]) over
     * {@code domain} via Gödel's finite-matrix reduction: G_infinity validity
     * over m ground atoms is equivalent to G_{m+2} validity.
     */
    public static Optional<Countermodel> checkValidityInGInfinity(
	    FolFormula formula, Set<Constant> domain) {
	int m = collectGroundAtoms(formula, domain).size();
	return checkValidityInGn(formula, domain, m + 2);
    }
    
    private static List<FolAtom> collectGroundAtoms(FolFormula formula, Set<Constant> domain) {
        Set<Predicate> predicates = new HashSet<>();
        collectPredicates(formula, predicates);

        Set<FolAtom> atoms = new HashSet<>();
        for (Predicate pred : predicates) {
            instantiatePredicate(pred, domain, new ArrayList<>(), atoms);
        }
        return new ArrayList<>(atoms);
    }

    private static void collectPredicates(RelationalFormula formula, Set<Predicate> out) {
        if (formula instanceof Tautology || formula instanceof Contradiction) {
            return;
        }
        if (formula instanceof FolAtom atom) {
            out.add(atom.getPredicate());
            return;
        }
        if (formula instanceof Negation neg) {
            collectPredicates(neg.getFormula(), out);
            return;
        }
        if (formula instanceof Conjunction conj) {
            for (RelationalFormula sub : conj.getFormulas()) {
        	collectPredicates(sub, out);
            }
            return;
        }
        if (formula instanceof Disjunction disj) {
            for (RelationalFormula sub : disj.getFormulas()) {
        	collectPredicates(sub, out);
            }
            return;
        }
        if (formula instanceof Implication imp) {
            collectPredicates(imp.getFormulas().getFirst(), out);
            collectPredicates(imp.getFormulas().getSecond(), out);
            return;
        }
        if (formula instanceof Equivalence eq) {
            collectPredicates(eq.getFormulas().getFirst(), out);
            collectPredicates(eq.getFormulas().getSecond(), out);
            return;
        }
        if (formula instanceof ForallQuantifiedFormula forall) {
            collectPredicates(forall.getFormula(), out);
            return;
        }
        if (formula instanceof ExistsQuantifiedFormula exists) {
            collectPredicates(exists.getFormula(), out);
            return;
        }
        throw new UnsupportedOperationException(
        	"Unsupported AST node: " + formula.getClass().getName()
        );
    }

    private static void instantiatePredicate(Predicate pred,
	    Set<Constant> domain, List<Term<?>> args, Set<FolAtom> out) {
	if (args.size() == pred.getArity()) {
	    out.add(new FolAtom(pred, new ArrayList<>(args)));
	    return;
	}
	for (Constant c : domain) {
	    args.add(c);
	    instantiatePredicate(pred, domain, args, out);
	    args.removeLast();
	}
    }

    private static boolean nextTuple(int[] tuple, int base) {
	for (int i = tuple.length - 1; i >= 0; i--) {
	    if (++tuple[i] < base)
		return true;
	    tuple[i] = 0;
	}
	return false;
    }
}
