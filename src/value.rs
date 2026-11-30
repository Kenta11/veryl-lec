use num_bigint::BigUint;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bit {
    Zero,
    One,
    X,
    Z,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value {
    width: usize,
    payload: BigUint,
    mask: BigUint,
}

impl Value {
    pub(crate) fn known(width: usize, v: BigUint) -> Self {
        Self {
            width,
            payload: v,
            mask: BigUint::default(),
        }
    }

    pub(crate) fn from_rails(width: usize, v: &BigUint, m: &BigUint, z: &BigUint) -> Self {
        let known = v ^ (v & m);
        Self {
            width,
            payload: known | (z & m),
            mask: m.clone(),
        }
    }

    pub fn width(&self) -> usize {
        self.width
    }

    pub fn bit(&self, i: usize) -> Bit {
        let i = i as u64;
        match (self.mask.bit(i), self.payload.bit(i)) {
            (false, false) => Bit::Zero,
            (false, true) => Bit::One,
            (true, false) => Bit::X,
            (true, true) => Bit::Z,
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let width = self.width;
        if self.mask.bits() == 0 {
            let digits = width.div_ceil(4);
            return write!(f, "{width}'h{:0>digits$}", self.payload.to_str_radix(16));
        }
        let bits: String = (0..width)
            .rev()
            .map(|b| match self.bit(b) {
                Bit::Zero => '0',
                Bit::One => '1',
                Bit::X => 'x',
                Bit::Z => 'z',
            })
            .collect();
        write!(f, "{width}'b{bits}")
    }
}
