"""Count the set bits in an integer on Python 3.9 and later."""

try:
    popcount = int.bit_count
except AttributeError:  # Python 3.9
    def popcount(value: int) -> int:
        return bin(value).count("1")
