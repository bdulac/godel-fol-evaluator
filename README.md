# Gödel-FOL evaluator
Extending the Tweety Project First-Order-Logic evaluator with a Gödel min / max algebra.
A single interface :
> public interface TruthAlgebra<T> extends Comparator<T> {
>
>	T bottom();
>
>	T top();
>
>	default T min(T a, T b) {
>	    return compare(a, b) <= 0 ? a : b;
>	}
>
>	default T max(T a, T b) {
>	    return compare(a, b) >= 0 ? a : b;
>	}
>
>	default T implies(T a, T b) {
>	    return compare(a, b) <= 0 ? top() : b;
>	}
>
>	default T negate(T a) {
>	    return compare(a, bottom()) == 0 ? top() : bottom();
>	}
>
>}
