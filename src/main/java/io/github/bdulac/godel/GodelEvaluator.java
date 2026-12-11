package io.github.bdulac.godel;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.tweetyproject.logics.commons.syntax.Constant;
import org.tweetyproject.logics.commons.syntax.RelationalFormula;
import org.tweetyproject.logics.commons.syntax.interfaces.Term;
import org.tweetyproject.logics.commons.syntax.Variable;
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

public final class GodelEvaluator<T> {

    public record AtomKey(String predicate, List<String> args) {
	public static AtomKey of(FolAtom atom) {
	    List<String> argNames = new ArrayList<>();
	    for (Term<?> t : atom.getArguments()) {
		argNames.add(t.get().toString());
	    }
	    return new AtomKey(atom.getPredicate().getName(),
		    List.copyOf(argNames));
	}

	@Override
	public String toString() {
	    return args.isEmpty() ? predicate
		    : predicate + "(" + String.join(", ", args) + ")";
	}
    }

    public interface TruthAlgebra<T> extends Comparator<T> {
	T bottom();

	T top();

	default T min(T a, T b) {
	    return compare(a, b) <= 0 ? a : b;
	}

	default T max(T a, T b) {
	    return compare(a, b) >= 0 ? a : b;
	}

	default T implies(T a, T b) {
	    return compare(a, b) <= 0 ? top() : b;
	}

	default T negate(T a) {
	    return compare(a, bottom()) == 0 ? top() : bottom();
	}
    }

    public static final TruthAlgebra<Double> G_INFINITY = new TruthAlgebra<>() {
	@Override
	public Double bottom() {
	    return 0.0;
	}

	@Override
	public Double top() {
	    return 1.0;
	}

	@Override
	public int compare(Double a, Double b) {
	    return Double.compare(a, b);
	}
    };

    public static TruthAlgebra<Integer> gFinite(int n) {
	if (n < 2)
	    throw new IllegalArgumentException("G_n requires n >= 2");
	return new TruthAlgebra<>() {
	    @Override
	    public Integer bottom() {
		return 0;
	    }

	    @Override
	    public Integer top() {
		return n - 1;
	    }

	    @Override
	    public int compare(Integer a, Integer b) {
		return Integer.compare(a, b);
	    }
	};
    }

    private final TruthAlgebra<T> algebra;
    private final Set<Constant> domain;
    private final Map<AtomKey, T> assignment;

    public GodelEvaluator(TruthAlgebra<T> algebra, Set<Constant> domain,
	    Map<FolAtom, T> atomAssignment) {
	this.algebra = algebra;
	this.domain = Set.copyOf(domain);
	Map<AtomKey, T> normalized = new HashMap<>();
	for (var entry : atomAssignment.entrySet()) {
	    normalized.put(AtomKey.of(entry.getKey()), entry.getValue());
	}
	this.assignment = Map.copyOf(normalized);
    }

    static <T> GodelEvaluator<T> fromKeyMap(TruthAlgebra<T> algebra,
	    Set<Constant> domain, Map<AtomKey, T> keyAssignment) {
	return new GodelEvaluator<>(algebra, domain, keyAssignment, true);
    }

    private GodelEvaluator(TruthAlgebra<T> algebra, Set<Constant> domain,
	    Map<AtomKey, T> keyAssignment, boolean internal) {
	this.algebra = algebra;
	this.domain = Set.copyOf(domain);
	this.assignment = Map.copyOf(keyAssignment);
    }

    public T evaluate(RelationalFormula formula) {
	if (formula instanceof Tautology)
	    return algebra.top();
	if (formula instanceof Contradiction)
	    return algebra.bottom();
	if (formula instanceof FolAtom atom) {
	    AtomKey key = AtomKey.of(atom);
	    T val = assignment.get(key);
	    if (val == null) {
		throw new IllegalArgumentException(
			"Unassigned ground atom: " + key);
	    }
	    return val;
	}
	if (formula instanceof Negation neg) {
	    return algebra.negate(evaluate(neg.getFormula()));
	}
	if (formula instanceof Conjunction conj) {
	    T acc = algebra.top();
	    for (RelationalFormula sub : conj.getFormulas()) {
		acc = algebra.min(acc, evaluate(sub));
	    }
	    return acc;
	}
	if (formula instanceof Disjunction disj) {
	    T acc = algebra.bottom();
	    for (RelationalFormula sub : disj) {
		acc = algebra.max(acc, evaluate(sub));
	    }
	    return acc;
	}
	if (formula instanceof Implication imp) {
	    return algebra.implies(evaluate(imp.getFormulas().getFirst()),
		    evaluate(imp.getFormulas().getSecond()));
	}
	if (formula instanceof Equivalence eq) {
	    T l = evaluate(eq.getFormulas().getFirst());
	    T r = evaluate(eq.getFormulas().getSecond());
	    return algebra.min(algebra.implies(l, r), algebra.implies(r, l));
	}
	if (formula instanceof ForallQuantifiedFormula forall) {
	    return evaluateQuantifier(forall.getQuantifierVariables(),
		    forall.getFormula(), true);
	}
	if (formula instanceof ExistsQuantifiedFormula exists) {
	    return evaluateQuantifier(exists.getQuantifierVariables(),
		    exists.getFormula(), false);
	}
	throw new UnsupportedOperationException(
		"Unsupported AST node: " + formula.getClass().getName());
    }

    private T evaluateQuantifier(Set<Variable> vars, FolFormula inner,
	    boolean isForall) {
	List<Variable> varList = new ArrayList<>(vars);
	Variable head = varList.getFirst();
	FolFormula remainder = (varList
		.size() == 1)
			? inner
			: (isForall
				? new ForallQuantifiedFormula(inner,
					Set.copyOf(varList.subList(1,
						varList.size())))
				: new ExistsQuantifiedFormula(inner, Set.copyOf(
					varList.subList(1, varList.size()))));

	T acc = isForall ? algebra.top() : algebra.bottom();
	for (Constant c : domain) {
	    FolFormula substituted = (FolFormula) remainder.substitute(head, c);
	    T subVal = evaluate(substituted);
	    acc = isForall ? algebra.min(acc, subVal)
		    : algebra.max(acc, subVal);
	    if (isForall && algebra.compare(acc, algebra.bottom()) == 0)
		break;
	    if (!isForall && algebra.compare(acc, algebra.top()) == 0)
		break;
	}
	return acc;
    }
}
